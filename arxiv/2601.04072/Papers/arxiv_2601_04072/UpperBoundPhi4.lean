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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Branching Selector for Formula Type `4` (`Φ_4`)

This module formalizes the complete computable branching/promotion selector `selectActionPhi4` and
soundness proof `selectActionPhi4_spec` for monotone 3-CNFs with at least four 2-clauses
(`UpperBounds/threeclauses/phi3_four2clause.tex`, cases `P(4, 1)` through `P(4, 3)` for odd `s`,
and promotion to Type `3` or 4-star branching for even `s`).

## Main definitions

- `selectActionPhi4`: computable branching/promotion selector for cleaned monotone 3-CNFs in
  family `4`.

## Main results

- `branchSpec_phi4_even_star`: 4-star branching for even `s` (`79 / 84 < 1`).
- `branchSpec_phi4_odd_3`: case `P(4, 3)` (vertex in `≥ 3` 2-clauses, odd `s`, ratio sum `1`).
- `branchSpec_phi4_odd_2`: case `P(4, 2)` (vertex in `2` 2-clauses with `2` other disjoint
  2-clauses avoiding it, odd `s`, ratio sum `16 / 17`).
- `branchSpec_phi4_odd_1`: case `P(4, 1)` (four pairwise disjoint 2-clauses, odd `s`, ratio sum
  `16 / 17`).
- `selectActionPhi4_spec`: full `BranchActionSpec` soundness certificate for Type `4`.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF

variable {α : Type*}

/-! ### Private Helpers -/

private theorem twoClauses_disjoint_of_notMem [DecidableEq α] {F : MonotoneCNF α}
    {C : Finset α} {a : α} (hC : C ∈ F.twoClauses) (ha : a ∉ C) :
    C ∈ (F.restrict {a} ∅).twoClauses := by
  obtain ⟨hCF, hC2⟩ := mem_twoClauses.mp hC
  rw [mem_twoClauses]
  refine ⟨mem_restrict_clauses.mpr ⟨C, hCF, disjoint_singleton_right.mpr ha, sdiff_empty⟩, hC2⟩

private theorem twoClauses_survive_pair [DecidableEq α] {F : MonotoneCNF α}
    {C : Finset α} {a b : α} (hC : C ∈ F.twoClauses) (ha : a ∉ C) (hb : b ∉ C) :
    C ∈ (F.restrict {b} {a}).twoClauses := by
  obtain ⟨hCF, hC2⟩ := mem_twoClauses.mp hC
  rw [mem_twoClauses]
  refine ⟨mem_restrict_clauses.mpr ⟨C, hCF, disjoint_singleton_right.mpr hb,
    sdiff_eq_self_of_disjoint (disjoint_singleton_right.mpr ha)⟩, hC2⟩

private theorem validBranch_typeTwo_of_two [DecidableEq α] {F : MonotoneCNF α}
    {pos neg D₁ D₂ : Finset α}
    (hpos : pos ⊆ F.vars) (hneg : neg ⊆ F.vars) (hdisj : Disjoint pos neg)
    (hprog : 1 ≤ pos.card + neg.card) (hnp : F.NoPairInThree)
    (h₁ : D₁ ∈ (F.restrict pos neg).twoClauses) (h₂ : D₂ ∈ (F.restrict pos neg).twoClauses)
    (hne : D₁ ≠ D₂) :
    ValidBranch F ⟨pos, neg, if Disjoint D₁ D₂ then .twoD else .twoO⟩ := by
  rw [validBranch_iff]
  refine ⟨hpos, hneg, hdisj, hprog, Or.inr ?_⟩
  split_ifs with hd
  · rw [inFamily_twoD_iff]
    refine ⟨?_, hnp.restrict pos neg⟩
    obtain ⟨h₁F, hc₁⟩ := mem_twoClauses.mp h₁
    obtain ⟨h₂F, hc₂⟩ := mem_twoClauses.mp h₂
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc₁
    obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp hc₂
    rw [hasType_twoD_iff]
    have hna : ∀ x ∈ ({a, b} : Finset α), ∀ y ∈ ({c, d} : Finset α), x ≠ y :=
      fun x hx y hy hxy ↦ Finset.disjoint_left.mp hd hx (hxy ▸ hy)
    exact ⟨a, b, c, d, hab, hcd, hna a (by simp) c (by simp), hna a (by simp) d (by simp),
      hna b (by simp) c (by simp), hna b (by simp) d (by simp), h₁F, h₂F⟩
  · rw [inFamily_twoO_iff]
    refine ⟨?_, hnp.restrict pos neg⟩
    obtain ⟨h₁F, hc₁⟩ := mem_twoClauses.mp h₁
    obtain ⟨h₂F, hc₂⟩ := mem_twoClauses.mp h₂
    obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨y, hy₁, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < D₁.card) x
    obtain ⟨z, hz₂, hzx⟩ := Finset.exists_mem_ne (by omega : 1 < D₂.card) x
    have hD₁ : D₁ = {x, y} := by
      have hsub : ({x, y} : Finset α) ⊆ D₁ := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hyx.symm, hc₁])).symm
    have hD₂ : D₂ = {x, z} := by
      have hsub : ({x, z} : Finset α) ⊆ D₂ := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hzx.symm, hc₂])).symm
    have hyz : y ≠ z := fun h ↦ hne (by rw [hD₁, hD₂, h])
    rw [hasType_twoO_iff]
    exact ⟨x, y, z, hyx.symm, hzx.symm, hyz, hD₁ ▸ h₁F, hD₂ ▸ h₂F⟩

/-! ### Branch-Spec Lemmas for Type `4` -/

/-- Even-`s` 4-star case: four 2-clauses `{a, b}, {a, c}, {a, d}, {a, e}` sharing `a`. -/
theorem branchSpec_phi4_even_star [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d e : α} (hdist : ([a, b, c, d, e] : List α).Nodup)
    (h1 : {a, b} ∈ F.clauses) (h2 : {a, c} ∈ F.clauses)
    (h3 : {a, d} ∈ F.clauses) (h4 : {a, e} ∈ F.clauses) :
    BranchSpec F .four t [⟨{a}, ∅, .zero⟩, ⟨{b, c, d, e}, {a}, .zero⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hdist
  have haV : a ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ h2 (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ h3 (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ h4 (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_zero (by simp [haV]) (empty_subset _) (disjoint_empty_right _) (by simp)
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption)
        (by simp [haV])
        (by simp [hab, hac, had, hae])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .zero⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hhit : ∀ z : α, {a, z} ∈ F.clauses → z ∈ γ := by
        intro z hz
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits hz
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl
        · exact (haγ hxγ).elim
        · exact hxγ
      have hbγ := hhit b h1
      have hcγ := hhit c h2
      have hdγ := hhit d h3
      have heγ := hhit e h4
      refine ⟨⟨{b, c, d, e}, {a}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · have h4c : ({b, c, d, e} : Finset α).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hde]
      · simp [hcd, hce]
      · simp [hbc, hbd, hbe]
    simp [heven, h4c]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(4, 3)` (`UpperBounds/threeclauses/phi3_four2clause.tex`, odd `s`): three 2-clauses
`{a, b}, {a, c}, {a, d}` sharing `a`. -/
theorem branchSpec_phi4_odd_3 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hodd : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 ≠ 0)
    {a b c d : α} (hdist : ([a, b, c, d] : List α).Nodup)
    (h1 : {a, b} ∈ F.clauses) (h2 : {a, c} ∈ F.clauses) (h3 : {a, d} ∈ F.clauses) :
    BranchSpec F .four t [⟨{a}, ∅, .zero⟩, ⟨{b, c, d}, {a}, .zero⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hdist
  have haV : a ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ h2 (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ h3 (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_zero (by simp [haV]) (empty_subset _) (disjoint_empty_right _) (by simp)
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
        (by simp [haV])
        (by simp [hab, hac, had])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .zero⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hhit : ∀ z : α, {a, z} ∈ F.clauses → z ∈ γ := by
        intro z hz
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits hz
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl
        · exact (haγ hxγ).elim
        · exact hxγ
      have hbγ := hhit b h1
      have hcγ := hhit c h2
      have hdγ := hhit d h3
      refine ⟨⟨{b, c, d}, {a}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · have h3c : ({b, c, d} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hcd]; simp [hbc, hbd]
    have hbf : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) = false := beq_false_of_ne hodd
    simp [hbf, h3c]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(4, 2)` (`UpperBounds/threeclauses/phi3_four2clause.tex`, odd `s`): `a` belongs to two
2-clauses `{a, b}, {a, c}`, and two distinct 2-clauses `D₁, D₂` avoid `a`. -/
theorem branchSpec_phi4_odd_2 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) (hodd : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 ≠ 0)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : {a, b} ∈ F.clauses) (h2 : {a, c} ∈ F.clauses)
    {D₁ D₂ : Finset α} (hD₁ : D₁ ∈ F.twoClauses) (hD₂ : D₂ ∈ F.twoClauses)
    (hne : D₁ ≠ D₂) (ha1 : a ∉ D₁) (ha2 : a ∉ D₂) :
    BranchSpec F .four t
      [⟨{a}, ∅, if Disjoint D₁ D₂ then .twoD else .twoO⟩, ⟨{b, c}, {a}, .zero⟩] := by
  have haV : a ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ h2 (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_typeTwo_of_two (by simp [haV]) (empty_subset _) (disjoint_empty_right _)
        (by simp) hnp (twoClauses_disjoint_of_notMem hD₁ ha1)
        (twoClauses_disjoint_of_notMem hD₂ ha2) hne
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        (by simp [haV])
        (by simp [hab, hac])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, if Disjoint D₁ D₂ then .twoD else .twoO⟩, by simp,
        singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits h1
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
      have hcγ : c ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits h2
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
      refine ⟨⟨{b, c}, {a}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · have h2c : ({b, c} : Finset α).card = 2 := card_pair hbc
    have hbf : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) = false := beq_false_of_ne hodd
    split_ifs <;> simp [hbf, h2c] <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(4, 1)` (`UpperBounds/threeclauses/phi3_four2clause.tex`, odd `s`): four pairwise
disjoint 2-clauses `{a, b}`, `D₁`, `D₂`, `D₃`. -/
theorem branchSpec_phi4_odd_1 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) (hodd : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 ≠ 0)
    {a b : α} (hab : a ≠ b) (habF : {a, b} ∈ F.clauses)
    {D₁ D₂ D₃ : Finset α}
    (hD₁ : D₁ ∈ F.twoClauses) (hD₂ : D₂ ∈ F.twoClauses) (hD₃ : D₃ ∈ F.twoClauses)
    (hne12 : D₁ ≠ D₂) (hne13 : D₁ ≠ D₃) (hne23 : D₂ ≠ D₃)
    (hdisj1 : Disjoint ({a, b} : Finset α) D₁)
    (hdisj2 : Disjoint ({a, b} : Finset α) D₂)
    (hdisj3 : Disjoint ({a, b} : Finset α) D₃)
    (hno : ∀ w : α, ¬ (w ∈ D₁ ∧ w ∈ D₂ ∧ w ∈ D₃)) :
    BranchSpec F .four t [⟨{a}, ∅, .three⟩, ⟨{b}, {a}, .three⟩] := by
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have ha1 : a ∉ D₁ := Finset.disjoint_left.mp hdisj1 (by simp)
  have hb1 : b ∉ D₁ := Finset.disjoint_left.mp hdisj1 (by simp)
  have ha2 : a ∉ D₂ := Finset.disjoint_left.mp hdisj2 (by simp)
  have hb2 : b ∉ D₂ := Finset.disjoint_left.mp hdisj2 (by simp)
  have ha3 : a ∉ D₃ := Finset.disjoint_left.mp hdisj3 (by simp)
  have hb3 : b ∉ D₃ := Finset.disjoint_left.mp hdisj3 (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_three_of_clauses (by simp [haV]) (empty_subset _) (disjoint_empty_right _)
        (by simp) hnp (twoClauses_disjoint_of_notMem hD₁ ha1)
        (twoClauses_disjoint_of_notMem hD₂ ha2) (twoClauses_disjoint_of_notMem hD₃ ha3)
        hne12 hne13 hne23 hno
    · exact validBranch_three_of_clauses (by simp [hbV]) (by simp [haV])
        (disjoint_singleton.mpr hab.symm) (by simp) hnp
        (twoClauses_survive_pair hD₁ ha1 hb1) (twoClauses_survive_pair hD₂ ha2 hb2)
        (twoClauses_survive_pair hD₃ ha3 hb3) hne12 hne13 hne23 hno
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .three⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits habF
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
      exact ⟨⟨{b}, {a}, .three⟩, by simp, singleton_subset_iff.mpr hbγ,
        disjoint_singleton_left.mpr haγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · have hbf : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) = false := beq_false_of_ne hodd
    simp [hbf]
    norm_num [phiRatio_true, phiRatio_false]

/-! ### Computable Selector for Type `4` -/

/-- Number of 2-clauses of `F` containing variable `x`. -/
private def twoDeg [DecidableEq α] (F : MonotoneCNF α) (x : α) : ℕ :=
  (F.twoClauses.filter fun C ↦ x ∈ C).card

/-- Sorted list of neighbors of `x` in 2-clauses of `F`. -/
private def twoNbrs [LinearOrder α] (F : MonotoneCNF α) (x : α) : List α :=
  (F.vars.filter fun y ↦ y ≠ x ∧ {x, y} ∈ F.clauses).sort (· ≤ ·)

/-- Computable branching/promotion selector for a cleaned monotone 3-CNF of Type `4`
(`UpperBounds/threeclauses/phi3_four2clause.tex`). -/
def selectActionPhi4 [LinearOrder α] (F : MonotoneCNF α) (t : ℕ) : BranchAction α :=
  if (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0 then
    -- Even `s`: if no single vertex belongs to all 2-clauses, promote to Type `3`!
    match findFinset F.vars fun a ↦ decide (4 ≤ twoDeg F a) with
    | some a =>
      match twoNbrs F a with
      | b :: c :: d :: e :: _ => .branch [⟨{a}, ∅, .zero⟩, ⟨{b, c, d, e}, {a}, .zero⟩]
      | _ => .promote .three
    | none => .promote .three
  else
    -- Odd `s`: P(4, 3), P(4, 2), or P(4, 1).
    match findFinset F.vars fun a ↦ decide (3 ≤ twoDeg F a) with
    | some a =>
      match twoNbrs F a with
      | b :: c :: d :: _ => .branch [⟨{a}, ∅, .zero⟩, ⟨{b, c, d}, {a}, .zero⟩]
      | _ => .branch []
    | none =>
      match findFinset F.vars fun a ↦ decide (2 ≤ twoDeg F a) with
      | some a =>
        match twoNbrs F a with
        | b :: c :: _ =>
          match findClause F fun D₁ ↦ decide (D₁.card = 2 ∧ a ∉ D₁) with
          | some D₁ =>
            match findClause F fun D₂ ↦ decide (D₂.card = 2 ∧ a ∉ D₂ ∧ D₂ ≠ D₁) with
            | some D₂ =>
              .branch [⟨{a}, ∅, if Disjoint D₁ D₂ then .twoD else .twoO⟩, ⟨{b, c}, {a}, .zero⟩]
            | none => .branch []
          | none => .branch []
        | _ => .branch []
      | none =>
        -- All vertices have `twoDeg ≤ 1`, so all 2-clauses are pairwise disjoint!
        match findClause F fun C ↦ decide (C.card = 2) with
        | some C =>
          match twoElems C with
          | some (a, b) => .branch [⟨{a}, ∅, .three⟩, ⟨{b}, {a}, .three⟩]
          | none => .branch []
        | none => .branch []

/-! ### Private Helper for `twoNbrs` Cardinality -/

private theorem length_twoNbrs_eq_twoDeg [LinearOrder α] (F : MonotoneCNF α) (a : α) :
    (twoNbrs F a).length = twoDeg F a := by
  unfold twoNbrs twoDeg
  rw [length_sort]
  refine Finset.card_bij (fun y _ ↦ ({a, y} : Finset α)) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter] at hy ⊢
    exact ⟨mem_twoClauses.mpr ⟨hy.2.2, card_pair hy.2.1.symm⟩, by simp⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    simp only [mem_filter] at hy₁ hy₂
    have hmem : y₁ ∈ ({a, y₂} : Finset α) := heq ▸ by simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact (hy₁.2.1 rfl).elim
    · rfl
  · intro C hC
    simp only [mem_filter, mem_twoClauses] at hC
    obtain ⟨⟨hCF, hC2⟩, haC⟩ := hC
    obtain ⟨y, hyC, hya⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) a
    have hCeq : C = {a, y} := by
      have hsub : ({a, y} : Finset α) ⊆ C := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hya.symm, hC2])).symm
    exact ⟨y, mem_filter.mpr ⟨F.clauses_subset C hCF hyC, hya, hCeq ▸ hCF⟩, hCeq.symm⟩

private theorem twoNbrs_pairwise_lt [LinearOrder α] (F : MonotoneCNF α) (a : α) :
    (twoNbrs F a).Pairwise (· < ·) :=
  (F.vars.filter fun y ↦ y ≠ a ∧ ({a, y} : Finset α) ∈ F.clauses).sortedLT_sort.pairwise

private theorem mem_twoNbrs [LinearOrder α] {F : MonotoneCNF α} {a y : α}
    (hy : y ∈ twoNbrs F a) : y ≠ a ∧ {a, y} ∈ F.clauses := by
  unfold twoNbrs at hy
  rw [mem_sort, mem_filter] at hy
  exact hy.2

/-- Soundness theorem for `selectActionPhi4` (`UpperBounds/threeclauses/phi3_four2clause.tex`). -/
theorem selectActionPhi4_spec [LinearOrder α] {F : MonotoneCNF α} {t : ℕ}
    (hk : F.IsKCNF 3) (hfam : F.InFamily .four) :
    BranchActionSpec F .four t (selectActionPhi4 F t) := by
  obtain ⟨hT4, hnp⟩ := inFamily_four_iff.mp hfam
  have h4c : 4 ≤ F.twoClauses.card := hasType_four_iff.mp hT4
  unfold selectActionPhi4
  by_cases heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0
  · have hbt : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) = true := beq_iff_eq.mpr heven
    simp only [hbt, ↓reduceIte]
    cases hp : findFinset F.vars fun a ↦ decide (4 ≤ twoDeg F a) with
    | none =>
      -- No vertex belongs to 4 distinct 2-clauses, so the first 3 2-clauses? Pick 4 distinct
      -- 2-clauses `C₁, C₂, C₃, C₄`; they have no common vertex, so some triple has no common vertex
      -- (in fact, if all triples had a common vertex, wait: check!).
      -- If `C₁ = {a,b}, C₂ = {a,c}, C₃ = {a,d}` share `a`, then `a ∉ C₄` (`twoDeg a ≤ 3`),
      -- so `{C₁, C₂, C₄}` cannot share a vertex unless `C₄ = {b, c}` — then `{C₁, C₃, C₄}` has NO
      -- common vertex (`b ∈ C₁ ∩ C₄` but `b ∉ C₃`; `c ∈ C₄ \ C₁`)!
      rw [branchActionSpec_promote_iff]
      refine ⟨by simp, ?_, by rw [phiBound_four_eq_three_of_even heven]⟩
      rw [inFamily_three_iff]
      refine ⟨?_, hnp⟩
      rw [hasType_three_iff]
      obtain ⟨S, hSsub, hS4⟩ := exists_subset_card_eq h4c
      obtain ⟨C₁, S₁, hC₁S₁, rfl, hS₁3⟩ := card_eq_succ.mp hS4
      obtain ⟨C₂, C₃, C₄, h23, h24, h34, hS₁eq⟩ := card_eq_three.mp hS₁3
      rw [hS₁eq] at hSsub hC₁S₁
      simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hC₁S₁
      obtain ⟨h12, h13, h14⟩ := hC₁S₁
      have hmem : ∀ C ∈ ({C₁, C₂, C₃, C₄} : Finset (Finset α)), C ∈ F.twoClauses :=
        fun C hC ↦ hSsub hC
      have hC₁ := hmem C₁ (by simp)
      have hC₂ := hmem C₂ (by simp)
      have hC₃ := hmem C₃ (by simp)
      have hC₄ := hmem C₄ (by simp)
      by_cases h123 : ∀ w : α, ¬ (w ∈ C₁ ∧ w ∈ C₂ ∧ w ∈ C₃)
      · exact ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, h12, h13, h23, h123⟩
      · push Not at h123
        obtain ⟨a, ha1, ha2, ha3⟩ := h123
        have haV : a ∈ F.vars := F.clauses_subset C₁ (mem_twoClauses.mp hC₁).1 ha1
        have hda : twoDeg F a < 4 := by
          have := findFinset_eq_none hp haV
          simp only [decide_eq_false_iff_not, not_le] at this
          exact this
        have ha4 : a ∉ C₄ := by
          intro ha4
          have hsub : ({C₁, C₂, C₃, C₄} : Finset (Finset α)) ⊆
              F.twoClauses.filter fun C ↦ a ∈ C := by
            intro C hC; simp only [mem_insert, mem_singleton] at hC
            rcases hC with rfl | rfl | rfl | rfl <;>
            exact mem_filter.mpr ⟨by assumption, by assumption⟩
          have hle := card_le_card hsub
          rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h34] at hle
          · unfold twoDeg at hda; omega
          · simp [h23, h24]
          · simp [h12, h13, h14]
        -- Now `C₁ = {a, b}`, `C₂ = {a, c}`, `C₃ = {a, d}` with `b, c, d` distinct and `a ∉ C₄`.
        obtain ⟨b, hb1, hba⟩ := Finset.exists_mem_ne (by rw [(mem_twoClauses.mp hC₁).2]; decide) a
        obtain ⟨c, hc2, hca⟩ := Finset.exists_mem_ne (by rw [(mem_twoClauses.mp hC₂).2]; decide) a
        obtain ⟨d, hd3, hda'⟩ := Finset.exists_mem_ne (by rw [(mem_twoClauses.mp hC₃).2]; decide) a
        have hC₁e : C₁ = {a, b} := by
          have hsub : ({a, b} : Finset α) ⊆ C₁ := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          exact (eq_of_subset_of_card_le hsub
            (by rw [card_pair hba.symm, (mem_twoClauses.mp hC₁).2])).symm
        have hC₂e : C₂ = {a, c} := by
          have hsub : ({a, c} : Finset α) ⊆ C₂ := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          exact (eq_of_subset_of_card_le hsub
            (by rw [card_pair hca.symm, (mem_twoClauses.mp hC₂).2])).symm
        have hC₃e : C₃ = {a, d} := by
          have hsub : ({a, d} : Finset α) ⊆ C₃ := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          exact (eq_of_subset_of_card_le hsub
            (by rw [card_pair hda'.symm, (mem_twoClauses.mp hC₃).2])).symm
        have hbc : b ≠ c := fun h ↦ h12 (by rw [hC₁e, hC₂e, h])
        -- Any common vertex of `C₁, C₂, C₄` lies in `C₁ ∩ C₂ = {a}`, contradicting `a ∉ C₄`!
        refine ⟨C₁, hC₁, C₂, hC₂, C₄, hC₄, h12, h14, h24, ?_⟩
        intro w ⟨hw1, hw2, hw4⟩
        rw [hC₁e, mem_insert, mem_singleton] at hw1
        rw [hC₂e, mem_insert, mem_singleton] at hw2
        rcases hw1 with rfl | rfl
        · exact ha4 hw4
        · rcases hw2 with rfl | hEq
          · exact hba rfl
          · exact hbc hEq
    | some a =>
      obtain ⟨haV, hdeg⟩ := findFinset_eq_some hp
      simp only [decide_eq_true_eq] at hdeg
      have hlen : 4 ≤ (twoNbrs F a).length := by rw [length_twoNbrs_eq_twoDeg]; exact hdeg
      have hpw := twoNbrs_pairwise_lt F a
      cases hnb : twoNbrs F a with
      | nil => simp [hnb] at hlen
      | cons b l1 =>
        cases l1 with
        | nil => simp [hnb] at hlen
        | cons c l2 =>
          cases l2 with
          | nil => simp [hnb] at hlen
          | cons d l3 =>
            cases l3 with
            | nil => simp [hnb] at hlen
            | cons e rest =>
              rw [hnb] at hpw
              have hbc : b < c := (List.pairwise_cons.mp hpw).1 c (by simp)
              have hbd : b < d := (List.pairwise_cons.mp hpw).1 d (by simp)
              have hbe : b < e := (List.pairwise_cons.mp hpw).1 e (by simp)
              have hpw2 := (List.pairwise_cons.mp hpw).2
              have hcd : c < d := (List.pairwise_cons.mp hpw2).1 d (by simp)
              have hce : c < e := (List.pairwise_cons.mp hpw2).1 e (by simp)
              have hde : d < e :=
                (List.pairwise_cons.mp (List.pairwise_cons.mp hpw2).2).1 e (by simp)
              obtain ⟨hba, h1⟩ := mem_twoNbrs (by rw [hnb]; simp : b ∈ twoNbrs F a)
              obtain ⟨hca, h2⟩ := mem_twoNbrs (by rw [hnb]; simp : c ∈ twoNbrs F a)
              obtain ⟨hda, h3⟩ := mem_twoNbrs (by rw [hnb]; simp : d ∈ twoNbrs F a)
              obtain ⟨hea, h4⟩ := mem_twoNbrs (by rw [hnb]; simp : e ∈ twoNbrs F a)
              have hdist : ([a, b, c, d, e] : List α).Nodup := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
                exact ⟨⟨hba.symm, hca.symm, hda.symm, hea.symm⟩,
                  ⟨hbc.ne, hbd.ne, hbe.ne⟩, ⟨hcd.ne, hce.ne⟩, hde.ne⟩
              simp only [hnb]
              exact branchActionSpec_branch_iff.mpr
                (branchSpec_phi4_even_star heven hdist h1 h2 h3 h4)
  · -- Odd `s`
    have hbf : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) = false := beq_false_of_ne heven
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    cases hp3 : findFinset F.vars fun a ↦ decide (3 ≤ twoDeg F a) with
    | some a =>
      obtain ⟨haV, hdeg⟩ := findFinset_eq_some hp3
      simp only [decide_eq_true_eq] at hdeg
      have hlen : 3 ≤ (twoNbrs F a).length := by rw [length_twoNbrs_eq_twoDeg]; exact hdeg
      have hpw := twoNbrs_pairwise_lt F a
      cases hnb : twoNbrs F a with
      | nil => simp [hnb] at hlen
      | cons b l1 =>
        cases l1 with
        | nil => simp [hnb] at hlen
        | cons c l2 =>
          cases l2 with
          | nil => simp [hnb] at hlen
          | cons d rest =>
            rw [hnb] at hpw
            have hbc : b < c := (List.pairwise_cons.mp hpw).1 c (by simp)
            have hbd : b < d := (List.pairwise_cons.mp hpw).1 d (by simp)
            have hcd : c < d := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 d (by simp)
            obtain ⟨hba, h1⟩ := mem_twoNbrs (by rw [hnb]; simp : b ∈ twoNbrs F a)
            obtain ⟨hca, h2⟩ := mem_twoNbrs (by rw [hnb]; simp : c ∈ twoNbrs F a)
            obtain ⟨hda, h3⟩ := mem_twoNbrs (by rw [hnb]; simp : d ∈ twoNbrs F a)
            have hdist : ([a, b, c, d] : List α).Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
              exact ⟨⟨hba.symm, hca.symm, hda.symm⟩, ⟨hbc.ne, hbd.ne⟩, hcd.ne⟩
            simp only [hnb]
            exact branchActionSpec_branch_iff.mpr (branchSpec_phi4_odd_3 heven hdist h1 h2 h3)
    | none =>
      cases hp2 : findFinset F.vars fun a ↦ decide (2 ≤ twoDeg F a) with
      | some a =>
        obtain ⟨haV, hdeg⟩ := findFinset_eq_some hp2
        simp only [decide_eq_true_eq] at hdeg
        have hdeg_le2 : twoDeg F a ≤ 2 := by
          have := findFinset_eq_none hp3 haV
          simp only [decide_eq_false_iff_not, not_le] at this
          omega
        have hlen : 2 ≤ (twoNbrs F a).length := by rw [length_twoNbrs_eq_twoDeg]; exact hdeg
        have hpw := twoNbrs_pairwise_lt F a
        cases hnb : twoNbrs F a with
        | nil => simp [hnb] at hlen
        | cons b l1 =>
          cases l1 with
          | nil => simp [hnb] at hlen
          | cons c rest =>
            rw [hnb] at hpw
            have hbc : b < c := (List.pairwise_cons.mp hpw).1 c (by simp)
            obtain ⟨hba, h1⟩ := mem_twoNbrs (by rw [hnb]; simp : b ∈ twoNbrs F a)
            obtain ⟨hca, h2⟩ := mem_twoNbrs (by rw [hnb]; simp : c ∈ twoNbrs F a)
            have hcard_not : 2 ≤ (F.twoClauses.filter fun D ↦ a ∉ D).card := by
              have hsplit := card_filter_add_card_filter_not
                (s := F.twoClauses) (p := fun D ↦ a ∈ D)
              unfold twoDeg at hdeg_le2
              omega
            cases hpd1 : findClause F fun D₁ ↦ decide (D₁.card = 2 ∧ a ∉ D₁) with
            | none =>
              exfalso
              have hpos : 0 < (F.twoClauses.filter fun D ↦ a ∉ D).card := by omega
              obtain ⟨D, hD⟩ := card_pos.mp hpos
              obtain ⟨hD2, haD⟩ := mem_filter.mp hD
              obtain ⟨hDF, hDc⟩ := mem_twoClauses.mp hD2
              have hf := findClause_eq_none hk hpd1 hDF
              simp [hDc, haD] at hf
            | some D₁ =>
              obtain ⟨hD₁F, hsp1⟩ := findClause_eq_some hpd1
              simp only [decide_eq_true_eq] at hsp1
              have hD₁ : D₁ ∈ F.twoClauses := mem_twoClauses.mpr ⟨hD₁F, hsp1.1⟩
              cases hpd2 : findClause F fun D₂ ↦ decide (D₂.card = 2 ∧ a ∉ D₂ ∧ D₂ ≠ D₁) with
              | none =>
                exfalso
                have h1lt : 1 < (F.twoClauses.filter fun D ↦ a ∉ D).card := by omega
                obtain ⟨D₂, hD₂, hne⟩ := Finset.exists_mem_ne h1lt D₁
                obtain ⟨hD₂2, haD₂⟩ := mem_filter.mp hD₂
                obtain ⟨hD₂F, hD₂c⟩ := mem_twoClauses.mp hD₂2
                have hf := findClause_eq_none hk hpd2 hD₂F
                simp [hD₂c, haD₂, hne] at hf
              | some D₂ =>
                obtain ⟨hD₂F, hsp2⟩ := findClause_eq_some hpd2
                simp only [decide_eq_true_eq] at hsp2
                have hD₂ : D₂ ∈ F.twoClauses := mem_twoClauses.mpr ⟨hD₂F, hsp2.1⟩
                simp only [hnb, hpd1, hpd2]
                exact branchActionSpec_branch_iff.mpr (branchSpec_phi4_odd_2 hnp heven
                  hba.symm hca.symm hbc.ne h1 h2 hD₁ hD₂ hsp2.2.2.symm hsp1.2 hsp2.2.1)
      | none =>
        -- All vertices have `twoDeg ≤ 1`, so any two distinct 2-clauses are disjoint!
        have hdisj_all : ∀ C₁ ∈ F.twoClauses, ∀ C₂ ∈ F.twoClauses, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
          intro C₁ hC₁ C₂ hC₂ hne
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hxV : x ∈ F.vars := F.clauses_subset C₁ (mem_twoClauses.mp hC₁).1 hx1
          have hdx : twoDeg F x < 2 := by
            have := findFinset_eq_none hp2 hxV
            simp only [decide_eq_false_iff_not, not_le] at this
            exact this
          have hsub : ({C₁, C₂} : Finset (Finset α)) ⊆ F.twoClauses.filter fun D ↦ x ∈ D := by
            intro D hD; simp only [mem_insert, mem_singleton] at hD
            rcases hD with rfl | rfl
            · exact mem_filter.mpr ⟨hC₁, hx1⟩
            · exact mem_filter.mpr ⟨hC₂, hx2⟩
          have h2 := card_le_card hsub
          rw [card_pair hne] at h2
          unfold twoDeg at hdx
          omega
        cases hC0 : findClause F fun C ↦ decide (C.card = 2) with
        | none =>
          exfalso
          obtain ⟨C, hC⟩ := card_pos.mp (by omega : 0 < F.twoClauses.card)
          obtain ⟨hCF, hC2⟩ := mem_twoClauses.mp hC
          have hf := findClause_eq_none hk hC0 hCF
          simp [hC2] at hf
        | some C =>
          obtain ⟨hCF, hC2⟩ := findClause_eq_some hC0
          simp only [decide_eq_true_eq] at hC2
          have hC : C ∈ F.twoClauses := mem_twoClauses.mpr ⟨hCF, hC2⟩
          cases hte : twoElems C with
          | none =>
            exfalso
            obtain ⟨a, b, hte', -, -⟩ := twoElems_of_card_two hC2
            simp [hte'] at hte
          | some ab =>
            obtain ⟨a, b⟩ := ab
            obtain ⟨hab, hCeq⟩ := twoElems_eq_some hte
            have hrem : 3 ≤ (F.twoClauses.erase C).card := by
              rw [card_erase_of_mem hC]; omega
            obtain ⟨S, hSsub, hS3⟩ := exists_subset_card_eq hrem
            obtain ⟨D₁, D₂, D₃, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
            have hm1 := mem_erase.mp (hSsub (hSeq ▸ by simp : D₁ ∈ S))
            have hm2 := mem_erase.mp (hSsub (hSeq ▸ by simp : D₂ ∈ S))
            have hm3 := mem_erase.mp (hSsub (hSeq ▸ by simp : D₃ ∈ S))
            have hd1 : Disjoint ({a, b} : Finset α) D₁ :=
              hCeq ▸ hdisj_all C hC D₁ hm1.2 hm1.1.symm
            have hd2 : Disjoint ({a, b} : Finset α) D₂ :=
              hCeq ▸ hdisj_all C hC D₂ hm2.2 hm2.1.symm
            have hd3 : Disjoint ({a, b} : Finset α) D₃ :=
              hCeq ▸ hdisj_all C hC D₃ hm3.2 hm3.1.symm
            have hno : ∀ w : α, ¬ (w ∈ D₁ ∧ w ∈ D₂ ∧ w ∈ D₃) := fun w ⟨hw1, hw2, _⟩ ↦
              Finset.disjoint_left.mp (hdisj_all D₁ hm1.2 D₂ hm2.2 h12) hw1 hw2
            simp only [hte]
            exact branchActionSpec_branch_iff.mpr (branchSpec_phi4_odd_1 hnp heven hab.ne
              (hCeq ▸ hCF) hm1.2 hm2.2 hm3.2 h12 h13 h23 hd1 hd2 hd3 hno)

end Papers.arxiv_2601_04072
