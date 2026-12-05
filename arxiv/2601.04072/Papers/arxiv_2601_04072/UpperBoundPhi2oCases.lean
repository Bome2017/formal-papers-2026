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
public import Papers.arxiv_2601_04072.UpperBoundPhi0Cases
public import Papers.arxiv_2601_04072.UpperBoundPhi2dCases

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Case Lemmas for Formula Type `2o` (`Φ_{2o}`)

This module proves the individual `BranchSpec` lemmas for every case of Type `2o`
(`UpperBounds/twooverlapping/phi2o.tex`: odd `s` plus even-`s` cases `P(2o, 1)` through
`P(2o, 10)` and the degree-`(3, 2)` subcase with `codeg(b, c) = 1`).

## Main results

- `branchSpec_phi2o_odd`: 2-branch decomposition for odd deficit `s`.
- `branchSpec_phi2o_1`, `branchSpec_phi2o_2`, `branchSpec_phi2o_3`, `branchSpec_phi2o_4`,
  `branchSpec_phi2o_5a`, `branchSpec_phi2o_5b`, `branchSpec_phi2o_5c1`, `branchSpec_phi2o_5c2`,
  `branchSpec_phi2o_6`, `branchSpec_phi2o_7a`, `branchSpec_phi2o_7b`, `branchSpec_phi2o_7c`,
  `branchSpec_phi2o_8a`, `branchSpec_phi2o_8b`, `branchSpec_phi2o_9a`, `branchSpec_phi2o_9b`,
  `branchSpec_phi2o_10`: complete even-`s` case certificates.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF

variable {α : Type*}

private theorem validBranch_typeTwo_or_small [DecidableEq α] {F : MonotoneCNF α}
    {pos neg C₁ C₂ : Finset α}
    (hpos : pos ⊆ F.vars) (hneg : neg ⊆ F.vars) (hdisj : Disjoint pos neg)
    (hprog : 1 ≤ pos.card + neg.card) (hnp : F.NoPairInThree)
    (hC₁ : C₁ ∈ F.clauses) (hd₁ : Disjoint C₁ pos) (hc₁ : (C₁ \ neg).card ≤ 2)
    (hC₂ : C₂ ∈ F.clauses) (hd₂ : Disjoint C₂ pos) (hc₂ : (C₂ \ neg).card ≤ 2)
    (hne : C₁ \ neg ≠ C₂ \ neg) (j : FormulaType)
    (hj : j = typeTwoChoice (C₁ \ neg) (C₂ \ neg) ∨
      ((C₁ \ neg).card ≤ 1 ∨ (C₂ \ neg).card ≤ 1)) :
    ValidBranch F ⟨pos, neg, j⟩ := by
  have hm1 : C₁ \ neg ∈ (F.restrict pos neg).clauses :=
    mem_restrict_clauses.mpr ⟨C₁, hC₁, hd₁, rfl⟩
  have hm2 : C₂ \ neg ∈ (F.restrict pos neg).clauses :=
    mem_restrict_clauses.mpr ⟨C₂, hC₂, hd₂, rfl⟩
  by_cases hs1 : (C₁ \ neg).card ≤ 1
  · rw [validBranch_iff]; exact ⟨hpos, hneg, hdisj, hprog, Or.inl ⟨C₁ \ neg, hm1, hs1⟩⟩
  by_cases hs2 : (C₂ \ neg).card ≤ 1
  · rw [validBranch_iff]; exact ⟨hpos, hneg, hdisj, hprog, Or.inl ⟨C₂ \ neg, hm2, hs2⟩⟩
  have h1eq : (C₁ \ neg).card = 2 := by omega
  have h2eq : (C₂ \ neg).card = 2 := by omega
  have hjeq : j = typeTwoChoice (C₁ \ neg) (C₂ \ neg) := by
    rcases hj with h | (h | h)
    · exact h
    · exact (hs1 h).elim
    · exact (hs2 h).elim
  subst hjeq
  exact validBranch_typeTwoChoice hpos hneg hdisj hprog hnp
    (mem_twoClauses.mpr ⟨hm1, h1eq⟩) (mem_twoClauses.mpr ⟨hm2, h2eq⟩) hne

private theorem sdiff_triple_pair [DecidableEq α] {a x y : α} {neg : Finset α}
    (ha : a ∈ neg) (hx : x ∉ neg) (hy : y ∉ neg) :
    ({a, x, y} : Finset α) \ neg = {x, y} := by
  ext z
  simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hne⟩
    · exact (hne ha).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), hx⟩
    · exact ⟨Or.inr (Or.inr rfl), hy⟩

private theorem not_all_three_of_deg_a_two [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses) (hda : F.deg a ≤ 2)
    {γ : Finset α} (hγ : γ ∈ F.transversals t)
    (haγ : a ∈ γ) (hbγ : b ∈ γ) : c ∉ γ := by
  have hne : ({a, b} : Finset α) ≠ {a, c} := fun h ↦ by
    have : b ∈ ({a, c} : Finset α) := h ▸ by simp
    simp [hab.symm, hbc] at this
  intro hcγ
  exact notMem_of_forall_mem_exists_other ht hγ (fun C hC haC ↦ by
    rcases mem_two_of_deg_two hda habF (by simp) hacF (by simp) hne hC haC with rfl | rfl
    · exact ⟨b, by simp, hab.symm, hbγ⟩
    · exact ⟨c, by simp, hac.symm, hcγ⟩) haγ

private theorem triple_mem_vars_of_pairs [DecidableEq α] {F : MonotoneCNF α} {a b c : α}
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses) :
    a ∈ F.vars ∧ b ∈ F.vars ∧ c ∈ F.vars :=
  ⟨(F.pair_mem_vars habF).1, (F.pair_mem_vars habF).2, (F.pair_mem_vars hacF).2⟩

private theorem disjoint_pair_of_notMem [DecidableEq α] {γ : Finset α} {x y : α}
    (hx : x ∉ γ) (hy : y ∉ γ) : Disjoint ({x, y} : Finset α) γ := by
  rw [Finset.disjoint_left]; intro z hz1 hz2
  simp only [mem_insert, mem_singleton] at hz1
  rcases hz1 with rfl | rfl <;> contradiction

private theorem disjoint_pairs_of_ne [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint ({a, b} : Finset α) {c, d} := by
  rw [Finset.disjoint_left]; intro z hz1 hz2
  simp only [mem_insert, mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> contradiction

private theorem nodup_four {a b c d : α} (hdist : ([a, b, c, d] : List α).Nodup) :
    ((a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  exact hdist

private theorem pair_subset_of_mem [DecidableEq α] {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) : ({x, y} : Finset α) ⊆ s := by
  intro z hz; simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

private theorem validBranch_zero_pair_single [DecidableEq α] {F : MonotoneCNF α} {x y z : α}
    (hx : x ∈ F.vars) (hy : y ∈ F.vars) (hz : z ∈ F.vars) (hzx : z ≠ x) (hzy : z ≠ y) :
    ValidBranch F ⟨{x, y}, {z}, .zero⟩ :=
  validBranch_zero (pair_subset_of_mem hx hy) (by simp [hz]) (by simp [hzx, hzy])
    (one_le_card_add_of_mem_left (mem_insert_self _ _))

private theorem validBranch_zero_pair_pair [DecidableEq α] {F : MonotoneCNF α} {x y u v : α}
    (hx : x ∈ F.vars) (hy : y ∈ F.vars) (hu : u ∈ F.vars) (hv : v ∈ F.vars)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    ValidBranch F ⟨{x, y}, {u, v}, .zero⟩ :=
  validBranch_zero (pair_subset_of_mem hx hy) (pair_subset_of_mem hu hv)
    (disjoint_pairs_of_ne hxu hxv hyu hyv) (one_le_card_add_of_mem_left (mem_insert_self _ _))

private theorem validBranch_one_pair_pair_of_clause [DecidableEq α] {F : MonotoneCNF α}
    {x y u v : α} {C : Finset α}
    (hx : x ∈ F.vars) (hy : y ∈ F.vars) (hu : u ∈ F.vars) (hv : v ∈ F.vars)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hCF : C ∈ F.clauses) (hdisj : Disjoint C {x, y}) (hcard : (C \ {u, v}).card ≤ 2) :
    ValidBranch F ⟨{x, y}, {u, v}, .one⟩ :=
  validBranch_one_of_clause (pair_subset_of_mem hx hy) (pair_subset_of_mem hu hv)
    (disjoint_pairs_of_ne hxu hxv hyu hyv) (one_le_card_add_of_mem_left (mem_insert_self _ _))
    hCF hdisj hcard

private theorem covers_not_a_branch [DecidableEq α] {F : MonotoneCNF α} {γ : Finset α}
    (hTr : F.IsTransversal γ) {a b c : α} (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses)
    (haγ : a ∉ γ) {bs : List (Branch α)} (hmem : ⟨{b, c}, {a}, .zero⟩ ∈ bs) :
    ∃ br ∈ bs, br.pos ⊆ γ ∧ Disjoint br.neg γ :=
  ⟨⟨{b, c}, {a}, .zero⟩, hmem,
    pair_subset_of_mem (hTr.mem_other_of_pair habF haγ) (hTr.mem_other_of_pair hacF haγ),
    disjoint_singleton_left.mpr haγ⟩

/-- Odd-`s` 2-branch decomposition for Type `2o` (`phi2o.tex:15-24`). -/
theorem branchSpec_phi2o_odd [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hodd : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 ≠ 0)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses) :
    BranchSpec F .twoO t [⟨{a}, ∅, .zero⟩, ⟨{b, c}, {a}, .zero⟩] := by
  obtain ⟨haV, hbV, hcV⟩ := triple_mem_vars_of_pairs habF hacF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_zero (by simp [haV]) (empty_subset _) (disjoint_empty_right _) (by simp)
    · exact validBranch_zero_pair_single hbV hcV haV hab hac
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .zero⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · exact covers_not_a_branch hTr habF hacF haγ (by simp)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have hbf : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) = false := by simp [hodd]
    simp [hbf, h_bc]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2o, 1)` (even `s`): `a` appears in another clause `C` besides `{a, b}` and `{a, c}`. -/
theorem branchSpec_phi2o_1 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hk : F.IsKCNF 3) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses)
    {C : Finset α} (hCF : C ∈ F.clauses) (haC : a ∈ C) (hbC : b ∉ C) (hcC : c ∉ C) :
    BranchSpec F .twoO t [⟨{a}, ∅, .zero⟩, ⟨{b, c}, {a}, .one⟩] := by
  obtain ⟨haV, hbV, hcV⟩ := triple_mem_vars_of_pairs habF hacF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_zero (by simp [haV]) (empty_subset _) (disjoint_empty_right _) (by simp)
    · refine validBranch_one_of_clause
        (pair_subset_of_mem (by assumption) (by assumption))
        (by simp [haV]) (by simp [hab, hac]) (one_le_card_add_of_mem_left (mem_insert_self _ _)) hCF
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> contradiction)
        ?_
      rw [sdiff_singleton_eq_erase, card_erase_of_mem haC]
      have := hk.card_le hCF; omega
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .zero⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      have hcγ : c ∈ γ := hTr.mem_other_of_pair hacF haγ
      refine ⟨⟨{b, c}, {a}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    simp [heven, h_bc]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2o, 2)` (even `s`): `4 ≤ F.deg b` with `F.NoPairInThree`, `deg a = 2`, and three
outside 3-clauses `C₁, C₂, C₃` containing `b` (disjoint from `{a}`). Under `NoPairInThree`, their
`b`-erased pairs have no common vertex automatically. -/
theorem branchSpec_phi2o_2 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses)
    {C₁ C₂ C₃ : Finset α}
    (hC₁ : C₁ ∈ F.clauses) (hC₂ : C₂ ∈ F.clauses) (hC₃ : C₃ ∈ F.clauses)
    (hC₁3 : C₁.card = 3) (hC₂3 : C₂.card = 3) (hC₃3 : C₃.card = 3)
    (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃) (h23 : C₂ ≠ C₃)
    (hb1 : b ∈ C₁) (hb2 : b ∈ C₂) (hb3 : b ∈ C₃)
    (ha1 : a ∉ C₁) (ha2 : a ∉ C₂) (ha3 : a ∉ C₃) :
    BranchSpec F .twoO t [⟨{b}, ∅, .one⟩, ⟨{a}, {b}, .three⟩] := by
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · refine validBranch_one_of_clause (by simp [hbV]) (empty_subset _)
        (disjoint_empty_right _) (by simp) hacF (by simp [hab.symm, hbc]) ?_
      rw [sdiff_empty, card_pair hac]
    · have h2c : ∀ C ∈ F.clauses, C.card = 3 → b ∈ C → a ∉ C →
          C \ {b} ∈ (F.restrict {a} {b}).twoClauses := by
        intro C hCF hC3 hbC haC
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨C, hCF, disjoint_singleton_right.mpr haC, rfl⟩, ?_⟩
        rw [sdiff_singleton_eq_erase, card_erase_of_mem hbC, hC3]
      have hinj : ∀ A B : Finset α, b ∈ A → b ∈ B → A \ {b} = B \ {b} → A = B := by
        intro A B hA hB heq
        rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase] at heq
        rw [← insert_erase hA, ← insert_erase hB, heq]
      refine validBranch_three_of_clauses (by simp [haV]) (by simp [hbV])
        (disjoint_singleton.mpr hab) (by simp) hnp
        (h2c C₁ hC₁ hC₁3 hb1 ha1) (h2c C₂ hC₂ hC₂3 hb2 ha2) (h2c C₃ hC₃ hC₃3 hb3 ha3)
        (fun h ↦ h12 (hinj C₁ C₂ hb1 hb2 h))
        (fun h ↦ h13 (hinj C₁ C₃ hb1 hb3 h))
        (fun h ↦ h23 (hinj C₂ C₃ hb2 hb3 h)) ?_
      intro w ⟨hw1, hw2, hw3⟩
      rw [mem_sdiff, mem_singleton] at hw1 hw2 hw3
      have hsub : ({C₁, C₂, C₃} : Finset (Finset α)) ⊆ F.clauses.filter fun D ↦ b ∈ D ∧ w ∈ D := by
        intro D hD; simp only [mem_insert, mem_singleton] at hD
        rcases hD with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hC₁, hb1, hw1.1⟩
        · exact mem_filter.mpr ⟨hC₂, hb2, hw2.1⟩
        · exact mem_filter.mpr ⟨hC₃, hb3, hw3.1⟩
      have h3 := card_le_card hsub
      rw [card_insert_of_notMem, card_pair h23] at h3
      · have := (noPairInThree_iff.mp hnp) b w (Ne.symm hw1.2); omega
      · simp [h12, h13]
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases hbγ : b ∈ γ
    · exact ⟨⟨{b}, ∅, .one⟩, by simp, singleton_subset_iff.mpr hbγ, disjoint_empty_left _⟩
    · have haγ : a ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits habF
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
      exact ⟨⟨{a}, {b}, .three⟩, by simp, singleton_subset_iff.mpr haγ,
        disjoint_singleton_left.mpr hbγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := b) (by simp) (by simp)
  · simp [heven]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2o, 3)` (even `s`): `b` appears only in `{a, b}`. -/
theorem branchSpec_phi2o_3 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses) (hdb : F.deg b ≤ 1) :
    BranchSpec F .twoO t [⟨{a}, {b}, .zero⟩, ⟨{b, c}, {a}, .zero⟩] := by
  obtain ⟨haV, hbV, hcV⟩ := triple_mem_vars_of_pairs habF hacF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_zero (by simp [haV]) (by simp [hbV])
        (disjoint_singleton.mpr hab) (by simp)
    · exact validBranch_zero_pair_single hbV hcV haV hab hac
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · have hbγ : b ∉ γ := fun hb' ↦
        notMem_of_forall_mem_exists_other ht hγ (fun C hC hbC ↦ by
          rw [eq_of_mem_deg_one hdb habF (by simp) hC hbC]; exact ⟨a, by simp, hab, haγ⟩) hb'
      exact ⟨⟨{a}, {b}, .zero⟩, by simp, singleton_subset_iff.mpr haγ,
        disjoint_singleton_left.mpr hbγ⟩
    · exact covers_not_a_branch hTr habF hacF haγ (by simp)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    simp [heven, h_bc]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2o, 4)` (even `s`): `deg a ≤ 2`, and `{b, c, d}, {b, c, e}` both contain `{b, c}`. -/
theorem branchSpec_phi2o_4 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d e : α} (hdist : ([a, b, c, d, e] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses) (hda : F.deg a ≤ 2)
    (h1 : {b, c, d} ∈ F.clauses) (h2 : {b, c, e} ∈ F.clauses) :
    BranchSpec F .twoO t
      [ ⟨{a, d, e}, {b, c}, .zero⟩
      , ⟨{a, c}, {b}, .zero⟩
      , ⟨{a, b}, {c}, .zero⟩
      , ⟨{b, c}, {a}, .zero⟩ ] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hdist
  obtain ⟨haV, hbV, hcV⟩ := triple_mem_vars_of_pairs habF hacF
  have hdV : d ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ h2 (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
        (pair_subset_of_mem (by assumption) (by assumption))
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl <;>
            contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
    · exact validBranch_zero
        (pair_subset_of_mem (by assumption) (by assumption)) (by simp [hbV])
        (by simp [hab.symm, hbc])
            (one_le_card_add_of_mem_left (mem_insert_self _ _))
    · exact validBranch_zero
        (pair_subset_of_mem (by assumption) (by assumption)) (by simp [hcV])
        (by simp [hac.symm, hbc.symm])
            (one_le_card_add_of_mem_left (mem_insert_self _ _))
    · exact validBranch_zero_pair_single hbV hcV haV hab hac
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · by_cases hbγ : b ∈ γ
      · have hcγ : c ∉ γ := not_all_three_of_deg_a_two ht hab hac hbc habF hacF hda hγ
          haγ hbγ
        refine ⟨⟨{a, b}, {c}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr hcγ⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption
      · by_cases hcγ : c ∈ γ
        · refine ⟨⟨{a, c}, {b}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr hbγ⟩
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            assumption
        · have hdγ : d ∈ γ := by
            obtain ⟨x, hxγ, hxC⟩ := hTr.hits h1
            simp only [mem_insert, mem_singleton] at hxC
            rcases hxC with rfl | rfl | rfl <;> first | contradiction | exact hxγ
          have heγ : e ∈ γ := by
            obtain ⟨x, hxγ, hxC⟩ := hTr.hits h2
            simp only [mem_insert, mem_singleton] at hxC
            rcases hxC with rfl | rfl | rfl <;> first | contradiction | exact hxγ
          refine ⟨⟨{a, d, e}, {b, c}, .zero⟩, by simp, ?_, ?_⟩
          · intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · exact covers_not_a_branch hTr habF hacF haγ (by simp)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_right (x := c) (by simp) (by simp),
        Branch.exclusive_right (x := b) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := c) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := a) (by simp) (by simp)⟩
  · have h_ade : ({a, d, e} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hde]; simp [had, hae]
    have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    simp [heven, h_ade, h_bc, h_ac, h_ab]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2o, 5a)` (even `s`): `{b, c, d}`, `{b, e, f}`, `{c, g, h}` with `d ∉ {e, f}` and
`deg a ≤ 2`. -/
theorem branchSpec_phi2o_5a [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d : α} (hdist : ([a, b, c, d] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses) (hda : F.deg a ≤ 2)
    (hbcd : {b, c, d} ∈ F.clauses)
    {Cb Cc : Finset α} (hCb : Cb ∈ F.clauses) (hCc : Cc ∈ F.clauses)
    (hCb3 : Cb.card = 3) (hCc3 : Cc.card = 3)
    (hbCb : b ∈ Cb) (haCb : a ∉ Cb) (hcCb : c ∉ Cb) (hdCb : d ∉ Cb)
    (hcCc : c ∈ Cc) (haCc : a ∉ Cc) (hbCc : b ∉ Cc) :
    BranchSpec F .twoO t
      [ ⟨{a, b}, {c}, .one⟩
      , ⟨{a, c}, {b}, .one⟩
      , ⟨{a, d}, {b, c}, .one⟩
      , ⟨{b, c}, {a}, .zero⟩ ] := by
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := nodup_four hdist
  obtain ⟨haV, hbV, hcV⟩ := triple_mem_vars_of_pairs habF hacF
  have hdV : d ∈ F.vars := F.clauses_subset _ hbcd (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl
    · refine validBranch_one_of_clause
        (pair_subset_of_mem (by assumption) (by assumption)) (by simp [hcV])
        (by simp [hac.symm, hbc.symm])
            (one_le_card_add_of_mem_left (mem_insert_self _ _)) hCc
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> contradiction)
        ?_
      rw [sdiff_singleton_eq_erase, card_erase_of_mem hcCc, hCc3]
    · refine validBranch_one_of_clause
        (pair_subset_of_mem (by assumption) (by assumption)) (by simp [hbV])
        (by simp [hab.symm, hbc])
            (one_le_card_add_of_mem_left (mem_insert_self _ _)) hCb
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> contradiction)
        ?_
      rw [sdiff_singleton_eq_erase, card_erase_of_mem hbCb, hCb3]
    · refine validBranch_one_pair_pair_of_clause (by assumption) (by assumption)
        (by assumption) (by assumption) (by grind) (by grind) (by grind) (by grind) hCb
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> contradiction)
        ?_
      have hsub : Cb \ {b, c} ⊆ Cb.erase b := fun x hx ↦ by
        rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
        exact mem_erase.mpr ⟨hx.2.1, hx.1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hbCb, hCb3])
    · exact validBranch_zero_pair_single hbV hcV haV hab hac
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · by_cases hbγ : b ∈ γ
      · have hcγ := not_all_three_of_deg_a_two ht hab hac hbc habF hacF hda hγ haγ hbγ
        refine ⟨⟨{a, b}, {c}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr hcγ⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption
      · by_cases hcγ : c ∈ γ
        · refine ⟨⟨{a, c}, {b}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr hbγ⟩
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            assumption
        · have hdγ : d ∈ γ := by
            obtain ⟨x, hxγ, hxC⟩ := hTr.hits hbcd
            simp only [mem_insert, mem_singleton] at hxC
            rcases hxC with rfl | rfl | rfl <;> first | contradiction | exact hxγ
          refine ⟨⟨{a, d}, {b, c}, .one⟩, by simp, ?_, ?_⟩
          · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
              assumption
          · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · exact covers_not_a_branch hTr habF hacF haγ (by simp)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := b) (by simp) (by simp),
        Branch.exclusive_left (x := b) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := c) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := a) (by simp) (by simp)⟩
  · have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_ad : ({a, d} : Finset α).card = 2 := card_pair had
    have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    simp [heven, h_ab, h_ac, h_ad, h_bc]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2o, 5b)` / `5c2` (even `s`): `{b, c, d}` and `{b, d, f}` (`c ≠ f`, `deg a ≤ 2`,
`deg b ≤ 3`). This handles BOTH `deg c = 3` and `deg c = 2`!
- When `a = 1, b = 1, c = 0`, `b` only appears in `{a, b}, {b, c, d}, {b, d, f}`, so `d = 0` is
  forced; using `Cc` (if `deg c = 3`) yields Type `1` (`5/24`), and even WITHOUT `Cc` (`deg c = 2`)
  using Type `0` on `⟨{a, b}, {c}, .zero⟩` (`7/24`) ALSO sums to `7/24 + 7/24 + 5/12 = 1`! -/
theorem branchSpec_phi2o_5b [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (hnp : F.NoPairInThree)
    (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d f : α} (hdist : ([a, b, c, d, f] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses) (hda : F.deg a ≤ 2)
    (hbcd : {b, c, d} ∈ F.clauses) (hbdf : {b, d, f} ∈ F.clauses) :
    BranchSpec F .twoO t
      [⟨{a, b}, {c}, .zero⟩, ⟨{b, c}, {a}, .zero⟩, ⟨{a}, {b}, .twoO⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had, haf⟩, ⟨hbc, hbd, hbf⟩, ⟨hcd, hcf⟩, hdf⟩ := hdist
  obtain ⟨haV, hbV, hcV⟩ := triple_mem_vars_of_pairs habF hacF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · exact validBranch_zero
        (pair_subset_of_mem (by assumption) (by assumption)) (by simp [hcV])
        (by simp [hac.symm, hbc.symm])
            (one_le_card_add_of_mem_left (mem_insert_self _ _))
    · exact validBranch_zero_pair_single hbV hcV haV hab hac
    · exact validBranch_twoO_of_clauses (by simp [haV]) (by simp [hbV])
        (disjoint_singleton.mpr hab) (by simp) hnp hcd.symm hdf hcf
        hbcd (by simp [hab, hac, had])
        (by rw [sdiff_triple_pair (by simp) (by simp [hbc.symm]) (by simp [hbd.symm]), pair_comm])
        hbdf (by simp [hab, had, haf])
        (sdiff_triple_pair (by simp) (by simp [hbd.symm]) (by simp [hbf.symm]))
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · by_cases hbγ : b ∈ γ
      · have hcγ := not_all_three_of_deg_a_two ht hab hac hbc habF hacF hda hγ haγ hbγ
        refine ⟨⟨{a, b}, {c}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr hcγ⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption
      · exact ⟨⟨{a}, {b}, .twoO⟩, by simp, singleton_subset_iff.mpr haγ,
          disjoint_singleton_left.mpr hbγ⟩
    · exact covers_not_a_branch hTr habF hacF haγ (by simp)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := b) (by simp) (by simp)⟩,
      Branch.exclusive_right (x := a) (by simp) (by simp)⟩
  · have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    simp [heven, h_ab, h_bc]
    norm_num [phiRatio_true, phiRatio_false]

/-- Closed subcase `P(2o, 5c1)` (even `s`): `deg b = 3`, `deg c = 2`, `codeg b c = 1`, clauses
`{b, c, d}` and `Cb` (`b ∈ Cb`, `a, c, d ∉ Cb`), `deg a ≤ 2`. -/
theorem branchSpec_phi2o_5c1 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d : α} (hdist : ([a, b, c, d] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses)
    (hda : F.deg a ≤ 2) (hdc : F.deg c ≤ 2) (hbcd : {b, c, d} ∈ F.clauses)
    {Cb : Finset α} (hCb : Cb ∈ F.clauses) (hCb3 : Cb.card = 3)
    (hbCb : b ∈ Cb) (haCb : a ∉ Cb) (hcCb : c ∉ Cb) (hdCb : d ∉ Cb) :
    BranchSpec F .twoO t
      [ ⟨{b, c}, {a}, .zero⟩
      , ⟨{a, d}, {b, c}, .one⟩
      , ⟨{a, c}, {b, d}, .one⟩
      , ⟨{a, b}, {c}, .zero⟩ ] := by
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := nodup_four hdist
  obtain ⟨haV, hbV, hcV⟩ := triple_mem_vars_of_pairs habF hacF
  have hdV : d ∈ F.vars := F.clauses_subset _ hbcd (by simp)
  have hne_c : ({a, c} : Finset α) ≠ {b, c, d} := fun h ↦ by
    have : a ∈ ({b, c, d} : Finset α) := h ▸ (by simp); simp [hab, hac, had] at this
  have hc_only : ∀ C ∈ F.clauses, c ∈ C → C = {a, c} ∨ C = {b, c, d} := fun C hC hcC ↦
    mem_two_of_deg_two hdc hacF (by simp) hbcd (by simp) hne_c hC hcC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl
    · exact validBranch_zero_pair_single hbV hcV haV hab hac
    · refine validBranch_one_pair_pair_of_clause (by assumption) (by assumption)
        (by assumption) (by assumption) (by grind) (by grind) (by grind) (by grind) hCb
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> contradiction)
        ?_
      have hsub : Cb \ {b, c} ⊆ Cb.erase b := fun x hx ↦ by
        rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
        exact mem_erase.mpr ⟨hx.2.1, hx.1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hbCb, hCb3])
    · refine validBranch_one_pair_pair_of_clause (by assumption) (by assumption)
        (by assumption) (by assumption) (by grind) (by grind) (by grind) (by grind) hCb
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> contradiction)
        ?_
      have hsub : Cb \ {b, d} ⊆ Cb.erase b := fun x hx ↦ by
        rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
        exact mem_erase.mpr ⟨hx.2.1, hx.1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hbCb, hCb3])
    · exact validBranch_zero
        (pair_subset_of_mem (by assumption) (by assumption)) (by simp [hcV])
        (by simp [hac.symm, hbc.symm])
            (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · by_cases hbγ : b ∈ γ
      · have hcγ := not_all_three_of_deg_a_two ht hab hac hbc habF hacF hda hγ haγ hbγ
        refine ⟨⟨{a, b}, {c}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr hcγ⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption
      · by_cases hcγ : c ∈ γ
        · have hdγ : d ∉ γ := notMem_of_unique_critical_clause ht hγ hcγ
            (fun C hC hcC hne ↦ by
              rcases hc_only C hC hcC with rfl | rfl
              · exact ⟨a, by simp, hac, haγ⟩
              · exact (hne rfl).elim) (by simp) hcd.symm
          refine ⟨⟨{a, c}, {b, d}, .one⟩, by simp, ?_, ?_⟩
          · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
              assumption
          · exact disjoint_pair_of_notMem (by assumption) (by assumption)
        · have hdγ : d ∈ γ := by
            obtain ⟨x, hxγ, hxC⟩ := hTr.hits hbcd
            simp only [mem_insert, mem_singleton] at hxC
            rcases hxC with rfl | rfl | rfl <;> first | contradiction | exact hxγ
          refine ⟨⟨{a, d}, {b, c}, .one⟩, by simp, ?_, ?_⟩
          · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
              assumption
          · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · exact covers_not_a_branch hTr habF hacF haγ (by simp)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_right (x := a) (by simp) (by simp),
        Branch.exclusive_right (x := a) (by simp) (by simp),
        Branch.exclusive_right (x := a) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_right (x := c) (by simp) (by simp),
        Branch.exclusive_right (x := b) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := c) (by simp) (by simp)⟩
  · have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_ad : ({a, d} : Finset α).card = 2 := card_pair had
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_bd : ({b, d} : Finset α).card = 2 := card_pair hbd
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    simp [heven, h_bc, h_ad, h_ac, h_bd, h_ab]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2o, 6)` (even `s`): `deg b = 3`, `b` has two outside 3-clauses `Cb₁, Cb₂` and `c` has
an outside 3-clause `Cc` (all disjoint from `{a}`, `Cb₁` and `Cb₂` disjoint from `{c}`, `Cc`
disjoint from `{b}`). Note: `P(2o, 6)` doesn't even require `Cb₁ \ {b} = Cc \ {c}` — ANY
`deg b = 3` and `deg c ≥ 2` with `codeg b c = 0` gives `5/12 + 1/4 + 7/24 = 23/24`!! -/
theorem branchSpec_phi2o_6 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (hnp : F.NoPairInThree)
    (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses) (hda : F.deg a ≤ 2)
    {Cb₁ Cb₂ Cc : Finset α}
    (hCb₁ : Cb₁ ∈ F.clauses) (hCb₂ : Cb₂ ∈ F.clauses) (hCc : Cc ∈ F.clauses)
    (h13 : Cb₁.card = 3) (h23 : Cb₂.card = 3) (hc3 : Cc.card = 3) (h12 : Cb₁ ≠ Cb₂)
    (hb1 : b ∈ Cb₁) (hb2 : b ∈ Cb₂) (ha1 : a ∉ Cb₁) (ha2 : a ∉ Cb₂)
    (hcCc : c ∈ Cc) (haCc : a ∉ Cc) (hbCc : b ∉ Cc) :
    let j := typeTwoChoice (Cb₁.erase b) (Cb₂.erase b)
    BranchSpec F .twoO t [⟨{a}, {b}, j⟩, ⟨{a, b}, {c}, .one⟩, ⟨{b, c}, {a}, .zero⟩] := by
  obtain ⟨haV, hbV, hcV⟩ := triple_mem_vars_of_pairs habF hacF
  have hne_er : Cb₁ \ {b} ≠ Cb₂ \ {b} := fun heq ↦ by
    rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase] at heq
    exact h12 (by rw [← insert_erase hb1, ← insert_erase hb2, heq])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · refine validBranch_typeTwo_or_small (by simp [haV]) (by simp [hbV])
        (disjoint_singleton.mpr hab) (by simp) hnp
        hCb₁ (disjoint_singleton_right.mpr ha1)
          (by rw [sdiff_singleton_eq_erase, card_erase_of_mem hb1, h13])
        hCb₂ (disjoint_singleton_right.mpr ha2)
          (by rw [sdiff_singleton_eq_erase, card_erase_of_mem hb2, h23])
        hne_er _ (Or.inl (by simp [sdiff_singleton_eq_erase]))
    · refine validBranch_one_of_clause
        (pair_subset_of_mem (by assumption) (by assumption)) (by simp [hcV])
        (by simp [hac.symm, hbc.symm])
            (one_le_card_add_of_mem_left (mem_insert_self _ _)) hCc
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> contradiction)
        (by rw [sdiff_singleton_eq_erase, card_erase_of_mem hcCc, hc3])
    · exact validBranch_zero_pair_single hbV hcV haV hab hac
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · by_cases hbγ : b ∈ γ
      · have hcγ := not_all_three_of_deg_a_two ht hab hac hbc habF hacF hda hγ haγ hbγ
        refine ⟨⟨{a, b}, {c}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr hcγ⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption
      · exact ⟨⟨{a}, {b}, typeTwoChoice (Cb₁.erase b) (Cb₂.erase b)⟩, by simp,
          singleton_subset_iff.mpr haγ, disjoint_singleton_left.mpr hbγ⟩
    · exact covers_not_a_branch hTr habF hacF haγ (by simp)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_right (x := b) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := a) (by simp) (by simp)⟩
  · have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    rcases typeTwoChoice_mem (Cb₁.erase b) (Cb₂.erase b) with h | h <;> rw [h] <;>
      simp [heven, h_ab, h_bc] <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2o, 9a)` (even `s`): `deg a = deg b = deg c = 2`, `{b, c, d} ∈ F.clauses`, and
`deg d = 1`. -/
theorem branchSpec_phi2o_9a [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d : α} (hdist : ([a, b, c, d] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses) (hbcd : {b, c, d} ∈ F.clauses)
    (hda : F.deg a ≤ 2) (hdb : F.deg b ≤ 2) (hdc : F.deg c ≤ 2) (hdd : F.deg d ≤ 1) :
    BranchSpec F .twoO t
      [ ⟨{a, d}, {b, c}, .zero⟩
      , ⟨{a, c}, {b, d}, .zero⟩
      , ⟨{a, b}, {c, d}, .zero⟩
      , ⟨{b, c}, {a, d}, .zero⟩ ] := by
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := nodup_four hdist
  obtain ⟨haV, hbV, hcV⟩ := triple_mem_vars_of_pairs habF hacF
  have hdV : d ∈ F.vars := F.clauses_subset _ hbcd (by simp)
  have hne_b : ({a, b} : Finset α) ≠ {b, c, d} := fun h ↦ by
    have : a ∈ ({b, c, d} : Finset α) := h ▸ (by simp); simp [hab, hac, had] at this
  have hne_c : ({a, c} : Finset α) ≠ {b, c, d} := fun h ↦ by
    have : a ∈ ({b, c, d} : Finset α) := h ▸ (by simp); simp [hab, hac, had] at this
  have hb_only : ∀ C ∈ F.clauses, b ∈ C → C = {a, b} ∨ C = {b, c, d} := fun C hC hbC ↦
    mem_two_of_deg_two hdb habF (by simp) hbcd (by simp) hne_b hC hbC
  have hc_only : ∀ C ∈ F.clauses, c ∈ C → C = {a, c} ∨ C = {b, c, d} := fun C hC hcC ↦
    mem_two_of_deg_two hdc hacF (by simp) hbcd (by simp) hne_c hC hcC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl <;>
      exact validBranch_zero_pair_pair (by assumption) (by assumption)
        (by assumption) (by assumption) (by grind) (by grind) (by grind) (by grind)
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · by_cases hbγ : b ∈ γ
      · have hcγ := not_all_three_of_deg_a_two ht hab hac hbc habF hacF hda hγ haγ hbγ
        have hdγ := notMem_of_unique_critical_clause ht hγ hbγ
          (fun C hC hbC hne ↦ by
            rcases hb_only C hC hbC with rfl | rfl
            · exact ⟨a, by simp, hab, haγ⟩
            · exact (hne rfl).elim) (by simp) hbd.symm
        refine ⟨⟨{a, b}, {c, d}, .zero⟩, by simp, ?_, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            assumption
        · exact disjoint_pair_of_notMem (by assumption) (by assumption)
      · by_cases hcγ : c ∈ γ
        · have hdγ := notMem_of_unique_critical_clause ht hγ hcγ
            (fun C hC hcC hne ↦ by
              rcases hc_only C hC hcC with rfl | rfl
              · exact ⟨a, by simp, hac, haγ⟩
              · exact (hne rfl).elim) (by simp) hcd.symm
          refine ⟨⟨{a, c}, {b, d}, .zero⟩, by simp, ?_, ?_⟩
          · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
              assumption
          · exact disjoint_pair_of_notMem (by assumption) (by assumption)
        · have hdγ : d ∈ γ := by
            obtain ⟨x, hxγ, hxC⟩ := hTr.hits hbcd
            simp only [mem_insert, mem_singleton] at hxC
            rcases hxC with rfl | rfl | rfl <;> first | contradiction | exact hxγ
          refine ⟨⟨{a, d}, {b, c}, .zero⟩, by simp, ?_, ?_⟩
          · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
              assumption
          · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      have hcγ : c ∈ γ := hTr.mem_other_of_pair hacF haγ
      have hdγ : d ∉ γ := fun hd' ↦
        notMem_of_forall_mem_exists_other ht hγ (fun C hC hdC ↦ by
          rw [eq_of_mem_deg_one hdd hbcd (by simp) hC hdC]; exact ⟨b, by simp, hbd, hbγ⟩) hd'
      refine ⟨⟨{b, c}, {a, d}, .zero⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption
      · exact disjoint_pair_of_notMem (by assumption) (by assumption)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := d) (by simp) (by simp),
        Branch.exclusive_left (x := d) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := c) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := a) (by simp) (by simp)⟩
  · have h_ad : ({a, d} : Finset α).card = 2 := card_pair had
    have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_bd : ({b, d} : Finset α).card = 2 := card_pair hbd
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_cd : ({c, d} : Finset α).card = 2 := card_pair hcd
    simp [heven, h_ad, h_bc, h_ac, h_bd, h_ab, h_cd]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2o, 9b)` (even `s`): `deg a = deg b = deg c = 2`, `{b, c, d} ∈ F.clauses`, and `d`
appears in another 3-clause `Cd` disjoint from `{a, b, c}`. -/
theorem branchSpec_phi2o_9b [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d : α} (hdist : ([a, b, c, d] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses) (hbcd : {b, c, d} ∈ F.clauses)
    (hda : F.deg a ≤ 2) (hdb : F.deg b ≤ 2) (hdc : F.deg c ≤ 2)
    {Cd : Finset α} (hCd : Cd ∈ F.clauses) (hCd3 : Cd.card = 3)
    (hdCd : d ∈ Cd) (haCd : a ∉ Cd) (hbCd : b ∉ Cd) (hcCd : c ∉ Cd) :
    BranchSpec F .twoO t
      [ ⟨{a, d}, {b, c}, .zero⟩
      , ⟨{a, c}, {b, d}, .one⟩
      , ⟨{a, b}, {c, d}, .one⟩
      , ⟨{b, c}, {a}, .zero⟩ ] := by
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := nodup_four hdist
  obtain ⟨haV, hbV, hcV⟩ := triple_mem_vars_of_pairs habF hacF
  have hdV : d ∈ F.vars := F.clauses_subset _ hbcd (by simp)
  have hne_b : ({a, b} : Finset α) ≠ {b, c, d} := fun h ↦ by
    have : a ∈ ({b, c, d} : Finset α) := h ▸ (by simp); simp [hab, hac, had] at this
  have hne_c : ({a, c} : Finset α) ≠ {b, c, d} := fun h ↦ by
    have : a ∈ ({b, c, d} : Finset α) := h ▸ (by simp); simp [hab, hac, had] at this
  have hb_only : ∀ C ∈ F.clauses, b ∈ C → C = {a, b} ∨ C = {b, c, d} := fun C hC hbC ↦
    mem_two_of_deg_two hdb habF (by simp) hbcd (by simp) hne_b hC hbC
  have hc_only : ∀ C ∈ F.clauses, c ∈ C → C = {a, c} ∨ C = {b, c, d} := fun C hC hcC ↦
    mem_two_of_deg_two hdc hacF (by simp) hbcd (by simp) hne_c hC hcC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl
    · exact validBranch_zero
        (pair_subset_of_mem (by assumption) (by assumption))
        (pair_subset_of_mem (by assumption) (by assumption))
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
    · refine validBranch_one_of_clause
        (pair_subset_of_mem (by assumption) (by assumption))
        (pair_subset_of_mem (by assumption) (by assumption))
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hCd
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> contradiction)
        ?_
      have hsub : Cd \ {b, d} ⊆ Cd.erase d := fun x hx ↦ by
        rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
        exact mem_erase.mpr ⟨hx.2.2, hx.1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hdCd, hCd3])
    · refine validBranch_one_of_clause
        (pair_subset_of_mem (by assumption) (by assumption))
        (pair_subset_of_mem (by assumption) (by assumption))
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hCd
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> contradiction)
        ?_
      have hsub : Cd \ {c, d} ⊆ Cd.erase d := fun x hx ↦ by
        rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
        exact mem_erase.mpr ⟨hx.2.2, hx.1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hdCd, hCd3])
    · exact validBranch_zero_pair_single hbV hcV haV hab hac
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · by_cases hbγ : b ∈ γ
      · have hcγ := not_all_three_of_deg_a_two ht hab hac hbc habF hacF hda hγ haγ hbγ
        have hdγ := notMem_of_unique_critical_clause ht hγ hbγ
          (fun C hC hbC hne ↦ by
            rcases hb_only C hC hbC with rfl | rfl
            · exact ⟨a, by simp, hab, haγ⟩
            · exact (hne rfl).elim) (by simp) hbd.symm
        refine ⟨⟨{a, b}, {c, d}, .one⟩, by simp, ?_, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            assumption
        · exact disjoint_pair_of_notMem (by assumption) (by assumption)
      · by_cases hcγ : c ∈ γ
        · have hdγ := notMem_of_unique_critical_clause ht hγ hcγ
            (fun C hC hcC hne ↦ by
              rcases hc_only C hC hcC with rfl | rfl
              · exact ⟨a, by simp, hac, haγ⟩
              · exact (hne rfl).elim) (by simp) hcd.symm
          refine ⟨⟨{a, c}, {b, d}, .one⟩, by simp, ?_, ?_⟩
          · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
              assumption
          · exact disjoint_pair_of_notMem (by assumption) (by assumption)
        · have hdγ : d ∈ γ := by
            obtain ⟨x, hxγ, hxC⟩ := hTr.hits hbcd
            simp only [mem_insert, mem_singleton] at hxC
            rcases hxC with rfl | rfl | rfl <;> first | contradiction | exact hxγ
          refine ⟨⟨{a, d}, {b, c}, .zero⟩, by simp, ?_, ?_⟩
          · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
              assumption
          · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · exact covers_not_a_branch hTr habF hacF haγ (by simp)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := d) (by simp) (by simp),
        Branch.exclusive_left (x := d) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := c) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := a) (by simp) (by simp)⟩
  · have h_ad : ({a, d} : Finset α).card = 2 := card_pair had
    have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_bd : ({b, d} : Finset α).card = 2 := card_pair hbd
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_cd : ({c, d} : Finset α).card = 2 := card_pair hcd
    simp [heven, h_ad, h_bc, h_ac, h_bd, h_ab, h_cd]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2o, 10)` (even `s`): `deg a = deg b = deg c = 2`, `codeg b c = 0`, outside 3-clauses
`{b, d, e}` and `Cc` (`c ∈ Cc`, `a, b ∉ Cc`). -/
theorem branchSpec_phi2o_10 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d e : α} (hdist : ([a, b, c, d, e] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses)
    (hda : F.deg a ≤ 2) (hdb : F.deg b ≤ 2) (hbde : {b, d, e} ∈ F.clauses)
    {Cc : Finset α} (hCc : Cc ∈ F.clauses) (hCc3 : Cc.card = 3)
    (hcCc : c ∈ Cc) (haCc : a ∉ Cc) (hbCc : b ∉ Cc) :
    BranchSpec F .twoO t
      [⟨{a}, {b}, .one⟩, ⟨{a, b}, {c, d, e}, .one⟩, ⟨{b, c}, {a}, .zero⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hdist
  obtain ⟨haV, hbV, hcV⟩ := triple_mem_vars_of_pairs habF hacF
  have hdV : d ∈ F.vars := F.clauses_subset _ hbde (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ hbde (by simp)
  have hne_b : ({a, b} : Finset α) ≠ {b, d, e} := fun h ↦ by
    have : a ∈ ({b, d, e} : Finset α) := h ▸ (by simp); simp [hab, had, hae] at this
  have hb_only : ∀ C ∈ F.clauses, b ∈ C → C = {a, b} ∨ C = {b, d, e} := fun C hC hbC ↦
    mem_two_of_deg_two hdb habF (by simp) hbde (by simp) hne_b hC hbC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · refine validBranch_one_of_clause (by simp [haV]) (by simp [hbV])
        (disjoint_singleton.mpr hab) (by simp) hbde (by simp [hab, had, hae]) ?_
      rw [sdiff_triple_pair (by simp) (by simp [hbd.symm]) (by simp [hbe.symm]), card_pair hde]
    · refine validBranch_one_of_clause
        (pair_subset_of_mem (by assumption) (by assumption))
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl | rfl <;> contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hCc
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl <;> contradiction)
        ?_
      have hsub : Cc \ {c, d, e} ⊆ Cc.erase c := fun x hx ↦ by
        rw [mem_sdiff, mem_insert, mem_insert, mem_singleton, not_or] at hx
        exact mem_erase.mpr ⟨hx.2.1, hx.1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hcCc, hCc3])
    · exact validBranch_zero_pair_single hbV hcV haV hab hac
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · by_cases hbγ : b ∈ γ
      · have hcγ := not_all_three_of_deg_a_two ht hab hac hbc habF hacF hda hγ haγ hbγ
        have hcrit : ∀ C ∈ F.clauses, b ∈ C → C ≠ {b, d, e} → ∃ z ∈ C, z ≠ b ∧ z ∈ γ :=
          fun C hC hbC hne ↦ by
            rcases hb_only C hC hbC with rfl | rfl
            · exact ⟨a, by simp, hab, haγ⟩
            · exact (hne rfl).elim
        have hdγ := notMem_of_unique_critical_clause ht hγ hbγ hcrit
          (by simp) hbd.symm
        have heγ := notMem_of_unique_critical_clause ht hγ hbγ hcrit
          (by simp) hbe.symm
        refine ⟨⟨{a, b}, {c, d, e}, .one⟩, by simp, ?_, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            assumption
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1
          rcases hx1 with rfl | rfl | rfl <;> contradiction
      · exact ⟨⟨{a}, {b}, .one⟩, by simp, singleton_subset_iff.mpr haγ,
          disjoint_singleton_left.mpr hbγ⟩
    · exact covers_not_a_branch hTr habF hacF haγ (by simp)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_right (x := b) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := a) (by simp) (by simp)⟩
  · have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_cde : ({c, d, e} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hde]; simp [hcd, hce]
    have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    simp [heven, h_ab, h_cde, h_bc]
    norm_num [phiRatio_true, phiRatio_false]

end Papers.arxiv_2601_04072
