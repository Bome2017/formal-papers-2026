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
public import Papers.arxiv_2601_04072.UpperBoundPhi2dCases

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Case Lemmas for Formula Type `3` (`Φ_3`)

This module formalizes all individual branching-specification lemmas for monotone 3-CNFs of
Type `3` (three 2-clauses with no common vertex):
- Path configuration (`UpperBounds/threeclauses/phi3_path.tex`: `P(3-p, 1)`–`P(3-p, 2)`),
- Triangle configuration (`UpperBounds/threeclauses/phi3_triangle.tex`: `P(3-t, 1)`–`P(3-t, 3)`),
- Isolated 2-clause for odd `s` (`UpperBounds/threeclauses/phi3_isolated.tex`:
  `P(3-io, 1)`–`P(3-io, 3)`),
- Isolated 2-clause for even `s` (`UpperBounds/threeclauses/phi3_isolated.tex`:
  `P(3-ie, 1)`–`P(3-ie, 6)`).

## Main results

- `branchSpec_phi3_p1`, `branchSpec_phi3_p2`: path cases.
- `branchSpec_phi3_t1`, `branchSpec_phi3_t2_three`, `branchSpec_phi3_t2_two`,
  `branchSpec_phi3_t3`: triangle cases.
- `branchSpec_phi3_io1`, `branchSpec_phi3_io2`, `branchSpec_phi3_io3`: odd isolated cases.
- `branchSpec_phi3_ie1`, `branchSpec_phi3_ie4`, `branchSpec_phi3_ie3_three`,
  `branchSpec_phi3_ie3_two`, `branchSpec_phi3_ie6`, `branchSpec_phi3_ie2_two`,
  `branchSpec_phi3_ie2_three`, `branchSpec_phi3_ie2_ace`, `branchSpec_phi3_ie5`: even isolated
  cases.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF

variable {α : Type*}

/-! ### Private Structural Helpers -/

private theorem eq_of_deg_one_3 [DecidableEq α] {F : MonotoneCNF α} {x : α} {C₀ C : Finset α}
    (hdeg : F.deg x ≤ 1) (hC₀ : C₀ ∈ F.clauses) (hx₀ : x ∈ C₀)
    (hC : C ∈ F.clauses) (hx : x ∈ C) : C = C₀ := by
  by_contra hne
  have hsub : ({C₀, C} : Finset (Finset α)) ⊆ F.clauses.filter fun D ↦ x ∈ D := by
    intro D hD; simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact mem_filter.mpr ⟨hC₀, hx₀⟩
    · exact mem_filter.mpr ⟨hC, hx⟩
  have h2 := card_le_card hsub
  rw [card_pair (Ne.symm hne), ← deg_eq] at h2
  omega

private theorem mem_three_of_deg_three [DecidableEq α] {F : MonotoneCNF α} {x : α}
    {C₁ C₂ C₃ C : Finset α} (hdeg : F.deg x ≤ 3)
    (hC₁ : C₁ ∈ F.clauses) (hx₁ : x ∈ C₁)
    (hC₂ : C₂ ∈ F.clauses) (hx₂ : x ∈ C₂)
    (hC₃ : C₃ ∈ F.clauses) (hx₃ : x ∈ C₃)
    (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃) (h23 : C₂ ≠ C₃)
    (hC : C ∈ F.clauses) (hx : x ∈ C) : C = C₁ ∨ C = C₂ ∨ C = C₃ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hn1, hn2, hn3⟩ := hnot
  have hsub : ({C₁, C₂, C₃, C} : Finset (Finset α)) ⊆ F.clauses.filter fun D ↦ x ∈ D := by
    intro D hD; simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hC₁, hx₁⟩
    · exact mem_filter.mpr ⟨hC₂, hx₂⟩
    · exact mem_filter.mpr ⟨hC₃, hx₃⟩
    · exact mem_filter.mpr ⟨hC, hx⟩
  have h4 := card_le_card hsub
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hn3.symm, ← deg_eq] at h4
  · omega
  · simp [h23, hn2.symm]
  · simp [h12, h13, hn1.symm]

/-- A 2-clause disjoint from both `pos` and `neg` survives in `F.restrict pos neg`. -/
theorem twoClauses_of_disj_pos_neg [DecidableEq α] {F : MonotoneCNF α}
    {C pos neg : Finset α} (hC : C ∈ F.twoClauses) (hdp : Disjoint C pos) (hdn : Disjoint C neg) :
    C ∈ (F.restrict pos neg).twoClauses := by
  obtain ⟨hCF, hC2⟩ := mem_twoClauses.mp hC
  rw [mem_twoClauses]
  exact ⟨mem_restrict_clauses.mpr ⟨C, hCF, hdp, sdiff_eq_self_of_disjoint hdn⟩, hC2⟩

/-- `ValidBranch` for `typeTwoChoice D₁ D₂` from two distinct 2-clauses in `F.restrict pos neg`. -/
theorem validBranch_typeTwo_of_clauses [DecidableEq α] {F : MonotoneCNF α}
    {pos neg D₁ D₂ : Finset α}
    (hpos : pos ⊆ F.vars) (hneg : neg ⊆ F.vars) (hdisj : Disjoint pos neg)
    (hprog : 1 ≤ pos.card + neg.card) (hnp : F.NoPairInThree)
    (h₁ : D₁ ∈ (F.restrict pos neg).twoClauses) (h₂ : D₂ ∈ (F.restrict pos neg).twoClauses)
    (hne : D₁ ≠ D₂) :
    ValidBranch F ⟨pos, neg, typeTwoChoice D₁ D₂⟩ :=
  validBranch_typeTwoChoice hpos hneg hdisj hprog hnp h₁ h₂ hne

/-- Helper for `3-t, 3`: given two distinct clauses `C₁, C₂` of size `≤ 3` containing `a` and
disjoint from `pos`, `⟨pos, {a}, typeTwoChoice (C₁.erase a) (C₂.erase a)⟩` is a valid branch
(either a 1-clause is produced, or two distinct 2-clauses are produced). -/
private theorem validBranch_typeTwo_of_erased [DecidableEq α] {F : MonotoneCNF α}
    {pos C₁ C₂ : Finset α} {a : α}
    (hpos : pos ⊆ F.vars) (haV : a ∈ F.vars) (hdisj : Disjoint pos {a})
    (hprog : 1 ≤ pos.card + ({a} : Finset α).card) (hnp : F.NoPairInThree)
    (hC₁ : C₁ ∈ F.clauses) (hC₂ : C₂ ∈ F.clauses) (h12 : C₁ ≠ C₂)
    (hC₁le : C₁.card ≤ 3) (hC₂le : C₂.card ≤ 3)
    (ha₁ : a ∈ C₁) (ha₂ : a ∈ C₂) (hd₁ : Disjoint C₁ pos) (hd₂ : Disjoint C₂ pos) :
    ValidBranch F ⟨pos, {a}, typeTwoChoice (C₁.erase a) (C₂.erase a)⟩ := by
  by_cases hc1 : C₁.card ≤ 2
  · rw [validBranch_iff]
    refine ⟨hpos, by simp [haV], hdisj, hprog, Or.inl ?_⟩
    refine ⟨C₁ \ {a}, mem_restrict_clauses.mpr ⟨C₁, hC₁, hd₁, rfl⟩, ?_⟩
    rw [sdiff_singleton_eq_erase, card_erase_of_mem ha₁]; omega
  · by_cases hc2 : C₂.card ≤ 2
    · rw [validBranch_iff]
      refine ⟨hpos, by simp [haV], hdisj, hprog, Or.inl ?_⟩
      refine ⟨C₂ \ {a}, mem_restrict_clauses.mpr ⟨C₂, hC₂, hd₂, rfl⟩, ?_⟩
      rw [sdiff_singleton_eq_erase, card_erase_of_mem ha₂]; omega
    · have h21 : C₁.erase a ∈ (F.restrict pos {a}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨C₁, hC₁, hd₁, sdiff_singleton_eq_erase a C₁⟩, ?_⟩
        rw [card_erase_of_mem ha₁]; omega
      have h22 : C₂.erase a ∈ (F.restrict pos {a}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨C₂, hC₂, hd₂, sdiff_singleton_eq_erase a C₂⟩, ?_⟩
        rw [card_erase_of_mem ha₂]; omega
      have hne : C₁.erase a ≠ C₂.erase a := fun heq ↦
        h12 (by rw [← insert_erase ha₁, ← insert_erase ha₂, heq])
      exact validBranch_typeTwo_of_clauses hpos (by simp [haV]) hdisj hprog hnp h21 h22 hne

private theorem pairwise_exclusive_triangle_four [DecidableEq α] {a b c : α}
    {p₁ p₂ p₃ p₄ n₁ n₂ n₃ n₄ : Finset α} {c₁ c₂ c₃ c₄ : FormulaType}
    (h12 : b ∈ p₁ ∧ b ∈ n₂) (h13 : c ∈ p₁ ∧ c ∈ n₃) (h14 : a ∈ p₄ ∧ a ∈ n₁)
    (h23 : c ∈ p₂ ∧ c ∈ n₃) (h24 : b ∈ p₄ ∧ b ∈ n₂) (h34 : c ∈ p₄ ∧ c ∈ n₃) :
    ([⟨p₁, n₁, c₁⟩, ⟨p₂, n₂, c₂⟩, ⟨p₃, n₃, c₃⟩, ⟨p₄, n₄, c₄⟩] : List (Branch α)).Pairwise
      Branch.Exclusive := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
    and_self, and_true]
  exact ⟨⟨Branch.exclusive_left h12.1 h12.2, Branch.exclusive_left h13.1 h13.2,
      Branch.exclusive_right h14.1 h14.2⟩,
    ⟨Branch.exclusive_left h23.1 h23.2, Branch.exclusive_right h24.1 h24.2⟩,
    Branch.exclusive_right h34.1 h34.2⟩

private theorem nodup_four {a b c d : α} (hdist : ([a, b, c, d] : List α).Nodup) :
    ((a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  exact hdist

private theorem pair_subset_of_mem [DecidableEq α] {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) : ({x, y} : Finset α) ⊆ s := by
  intro z hz; simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

private theorem validBranch_one_of_outside_clause [DecidableEq α] {F : MonotoneCNF α}
    {x y z : α} {C : Finset α}
    (hxV : x ∈ F.vars) (hyV : y ∈ F.vars) (hzV : z ∈ F.vars) (hxz : x ≠ z) (hyz : y ≠ z)
    (hCF : C ∈ F.clauses) (hCle : C.card ≤ 3) (hzC : z ∈ C) (hxC : x ∉ C) (hyC : y ∉ C) :
    ValidBranch F ⟨{x, y}, {z}, .one⟩ := by
  refine validBranch_one_of_clause (pair_subset_of_mem hxV hyV)
    (by simp [hzV]) (by simp [hxz.symm, hyz.symm])
    (one_le_card_add_of_mem_left (mem_insert_self _ _)) hCF
    (by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [mem_insert, mem_singleton] at hw2
      rcases hw2 with rfl | rfl <;> contradiction) ?_
  rw [sdiff_singleton_eq_erase, card_erase_of_mem hzC]; omega

/-! ### Path Configuration (`UpperBounds/threeclauses/phi3_path.tex`) -/

/-- Case `P(3-p, 1)`: 3-edge path `{a, b}, {b, c}, {c, d}` with `deg b ≤ 2`. -/
theorem branchSpec_phi3_p1 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {a b c d : α} (hdist : ([a, b, c, d] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hbcF : {b, c} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses)
    (hdegb : F.deg b ≤ 2) :
    BranchSpec F .three t
      [⟨{a, c}, {b}, .zero⟩, ⟨{b, c}, {a}, .zero⟩, ⟨{b, d}, {c}, .zero⟩] := by
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := nodup_four hdist
  obtain ⟨haV, hbV⟩ := F.pair_mem_vars habF
  have hcV : c ∈ F.vars := F.clauses_subset _ hbcF (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ hcdF (by simp)
  have hne_ab_bc : ({a, b} : Finset α) ≠ {b, c} := fun h ↦ by
    have : a ∈ ({b, c} : Finset α) := h ▸ by simp
    simp [hab, hac] at this
  have hb_only : ∀ C ∈ F.clauses, b ∈ C → C = {a, b} ∨ C = {b, c} := fun C hC hbC ↦
    mem_two_of_deg_two hdegb habF (by simp) hbcF (by simp) hne_ab_bc hC hbC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · exact validBranch_zero (pair_subset_of_mem haV hcV)
        (by simp [hbV]) (by simp [hab.symm, hbc])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
    · exact validBranch_zero (pair_subset_of_mem hbV hcV)
        (by simp [haV]) (by simp [hab, hac])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
    · exact validBranch_zero (pair_subset_of_mem hbV hdV)
        (by simp [hcV]) (by simp [hbc.symm, hcd])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases hbγ : b ∈ γ
    · by_cases hcγ : c ∈ γ
      · have haγ : a ∉ γ := fun haγ ↦ notMem_of_forall_mem_exists_other ht hγ (fun C hC hbC ↦ by
          rcases hb_only C hC hbC with rfl | rfl
          · exact ⟨a, by simp, hab, haγ⟩
          · exact ⟨c, by simp, hbc.symm, hcγ⟩) hbγ
        refine ⟨⟨{b, c}, {a}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
        exact pair_subset_of_mem (by assumption) (by assumption)
      · have hdγ : d ∈ γ := hTr.mem_other_of_pair hcdF hcγ
        refine ⟨⟨{b, d}, {c}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr hcγ⟩
        exact pair_subset_of_mem (by assumption) (by assumption)
    · have haγ : a ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits habF
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
      have hcγ : c ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits hbcF
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
      refine ⟨⟨{a, c}, {b}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr hbγ⟩
      exact pair_subset_of_mem (by assumption) (by assumption)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    exact ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := c) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := c) (by simp) (by simp)⟩
  · have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_bd : ({b, d} : Finset α).card = 2 := card_pair hbd
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h_ac, h_bc, h_bd] <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(3-p, 2)`: 3-edge path `{a, b}, {b, c}, {c, d}` with an outside clause `Cb` on `b`
(`a, c ∉ Cb`, `Cb.card ≤ 3`). -/
theorem branchSpec_phi3_p2 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    {a b c d : α} (hdist : ([a, b, c, d] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hbcF : {b, c} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses)
    {Cb : Finset α} (hCb : Cb ∈ F.clauses) (hCble : Cb.card ≤ 3)
    (hbCb : b ∈ Cb) (haCb : a ∉ Cb) (hcCb : c ∉ Cb) :
    BranchSpec F .three t [⟨{b}, ∅, .one⟩, ⟨{a, c}, {b}, .one⟩] := by
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := nodup_four hdist
  obtain ⟨haV, hbV⟩ := F.pair_mem_vars habF
  have hcV : c ∈ F.vars := F.clauses_subset _ hbcF (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · refine validBranch_one_of_clause (by simp [hbV]) (empty_subset _) (disjoint_empty_right _)
        (by simp) hcdF (by simp [hbc, hbd]) ?_
      rw [sdiff_empty, card_pair hcd]
    · refine validBranch_one_of_clause (pair_subset_of_mem haV hcV)
        (by simp [hbV]) (by simp [hab.symm, hbc])
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hCb
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx2
          rcases hx2 with rfl | rfl <;> contradiction) ?_
      rw [sdiff_singleton_eq_erase, card_erase_of_mem hbCb]
      omega
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases hbγ : b ∈ γ
    · exact ⟨⟨{b}, ∅, .one⟩, by simp, singleton_subset_iff.mpr hbγ, disjoint_empty_left _⟩
    · have haγ : a ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits habF
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
      have hcγ : c ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits hbcF
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
      refine ⟨⟨{a, c}, {b}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr hbγ⟩
      exact pair_subset_of_mem (by assumption) (by assumption)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := b) (by simp) (by simp)
  · have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h_ac] <;> norm_num [phiRatio_true, phiRatio_false]

/-! ### Triangle Configuration (`UpperBounds/threeclauses/phi3_triangle.tex`) -/

/-- Case `P(3-t, 1)`: triangle `{a, b}, {b, c}, {a, c}` with `deg a ≤ 2`. -/
theorem branchSpec_phi3_t1 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habF : {a, b} ∈ F.clauses) (hbcF : {b, c} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses)
    (hdega : F.deg a ≤ 2) :
    BranchSpec F .three t
      [⟨{b, c}, {a}, .zero⟩, ⟨{a, c}, {b}, .zero⟩, ⟨{a, b}, {c}, .zero⟩] := by
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ hbcF (by simp)
  have hne_ab_ac : ({a, b} : Finset α) ≠ {a, c} := fun h ↦ by
    have : b ∈ ({a, c} : Finset α) := h ▸ by simp
    simp [hab.symm, hbc] at this
  have ha_only : ∀ C ∈ F.clauses, a ∈ C → C = {a, b} ∨ C = {a, c} := fun C hC haC ↦
    mem_two_of_deg_two hdega habF (by simp) hacF (by simp) hne_ab_ac hC haC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · exact validBranch_zero (pair_subset_of_mem hbV hcV)
        (by simp [haV]) (by simp [hab, hac])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
    · exact validBranch_zero (pair_subset_of_mem haV hcV)
        (by simp [hbV]) (by simp [hab.symm, hbc])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
    · exact validBranch_zero (pair_subset_of_mem haV hbV)
        (by simp [hcV]) (by simp [hac.symm, hbc.symm])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · by_cases hbγ : b ∈ γ
      · have hcγ : c ∉ γ := fun hcγ ↦ notMem_of_forall_mem_exists_other ht hγ (fun C hC haC ↦ by
          rcases ha_only C hC haC with rfl | rfl
          · exact ⟨b, by simp, hab.symm, hbγ⟩
          · exact ⟨c, by simp, hac.symm, hcγ⟩) haγ
        refine ⟨⟨{a, b}, {c}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr hcγ⟩
        exact pair_subset_of_mem (by assumption) (by assumption)
      · have hcγ : c ∈ γ := hTr.mem_other_of_pair hbcF hbγ
        refine ⟨⟨{a, c}, {b}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr hbγ⟩
        exact pair_subset_of_mem (by assumption) (by assumption)
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      have hcγ : c ∈ γ := hTr.mem_other_of_pair hacF haγ
      refine ⟨⟨{b, c}, {a}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
      exact pair_subset_of_mem (by assumption) (by assumption)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    exact ⟨⟨Branch.exclusive_left (x := b) (by simp) (by simp),
        Branch.exclusive_left (x := c) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := c) (by simp) (by simp)⟩
  · have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h_bc, h_ac, h_ab] <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(3-t, 2)` (3-clause variant): triangle `{a, b}, {b, c}, {a, c}`, `deg a ≤ 3` with
unique outside 3-clause `{a, d, e}`, and outside clauses `Cb` on `b` and `Cc` on `c`. -/
theorem branchSpec_phi3_t2_three [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {a b c d e : α}
    (hdist : ([a, b, c, d, e] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hbcF : {b, c} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses)
    (hadeF : {a, d, e} ∈ F.clauses) (hdega : F.deg a ≤ 3)
    {Cb Cc : Finset α} (hCb : Cb ∈ F.clauses) (hCble : Cb.card ≤ 3)
    (hbCb : b ∈ Cb) (haCb : a ∉ Cb) (hcCb : c ∉ Cb)
    (hCc : Cc ∈ F.clauses) (hCcle : Cc.card ≤ 3)
    (hcCc : c ∈ Cc) (haCc : a ∉ Cc) (hbCc : b ∉ Cc) :
    BranchSpec F .three t
      [ ⟨{b, c}, {a}, .one⟩
      , ⟨{a, c}, {b}, .one⟩
      , ⟨{a, b}, {c}, .one⟩
      , ⟨{a, b, c}, {d, e}, .zero⟩ ] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hdist
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ hbcF (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ hadeF (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ hadeF (by simp)
  have hne12 : ({a, b} : Finset α) ≠ {a, c} := fun h ↦ by
    have : b ∈ ({a, c} : Finset α) := h ▸ by simp
    simp [hab.symm, hbc] at this
  have hne13 : ({a, b} : Finset α) ≠ {a, d, e} := fun h ↦ by
    have : b ∈ ({a, d, e} : Finset α) := h ▸ by simp
    simp [hab.symm, hbd, hbe] at this
  have hne23 : ({a, c} : Finset α) ≠ {a, d, e} := fun h ↦ by
    have : c ∈ ({a, d, e} : Finset α) := h ▸ by simp
    simp [hac.symm, hcd, hce] at this
  have ha_only : ∀ C ∈ F.clauses, a ∈ C → C = {a, b} ∨ C = {a, c} ∨ C = {a, d, e} :=
    fun C hC haC ↦
      mem_three_of_deg_three hdega habF (by simp) hacF (by simp) hadeF (by simp)
        hne12 hne13 hne23 hC haC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl
    · refine validBranch_one_of_clause (pair_subset_of_mem hbV hcV)
        (by simp [haV]) (by simp [hab, hac])
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hadeF
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl <;>
            contradiction) ?_
      rw [sdiff_singleton_eq_erase, card_erase_of_mem (by simp : a ∈ ({a, d, e} : Finset α))]
      have h3 : ({a, d, e} : Finset α).card = 3 := by
        rw [card_insert_of_notMem, card_pair hde]; simp [had, hae]
      omega
    · exact validBranch_one_of_outside_clause haV hcV hbV hab hbc.symm hCb hCble hbCb haCb hcCb
    · exact validBranch_one_of_outside_clause haV hbV hcV hac hbc hCc hCcle hcCc haCc hbCc
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
        (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · by_cases hbγ : b ∈ γ
      · by_cases hcγ : c ∈ γ
        · have hcrit : ∀ C ∈ F.clauses, a ∈ C → C ≠ {a, d, e} → ∃ z ∈ C, z ≠ a ∧ z ∈ γ :=
            fun C hC haC hne ↦ by
              rcases ha_only C hC haC with rfl | rfl | rfl
              · exact ⟨b, by simp, hab.symm, hbγ⟩
              · exact ⟨c, by simp, hac.symm, hcγ⟩
              · exact (hne rfl).elim
          have hdγ := notMem_of_unique_critical_clause ht hγ haγ hcrit (by simp) had.symm
          have heγ := notMem_of_unique_critical_clause ht hγ haγ hcrit (by simp) hae.symm
          refine ⟨⟨{a, b, c}, {d, e}, .zero⟩, by simp, ?_, ?_⟩
          · intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [mem_insert, mem_singleton] at hx1
            rcases hx1 with rfl | rfl <;> contradiction
        · refine ⟨⟨{a, b}, {c}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr hcγ⟩
          exact pair_subset_of_mem (by assumption) (by assumption)
      · have hcγ : c ∈ γ := hTr.mem_other_of_pair hbcF hbγ
        refine ⟨⟨{a, c}, {b}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr hbγ⟩
        exact pair_subset_of_mem (by assumption) (by assumption)
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      have hcγ : c ∈ γ := hTr.mem_other_of_pair hacF haγ
      refine ⟨⟨{b, c}, {a}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
      exact pair_subset_of_mem (by assumption) (by assumption)
  · exact pairwise_exclusive_triangle_four (a := a) (b := b) (c := c)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_de : ({d, e} : Finset α).card = 2 := card_pair hde
    have h_abc : ({a, b, c} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hbc]; simp [hab, hac]
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h_bc, h_ac, h_ab, h_de, h_abc] <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(3-t, 2)` (2-clause variant): triangle `{a, b}, {b, c}, {a, c}`, `deg a ≤ 3` with
unique outside 2-clause `{a, d}`, and outside clauses `Cb` on `b` and `Cc` on `c`. -/
theorem branchSpec_phi3_t2_two [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {a b c d : α}
    (hdist : ([a, b, c, d] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hbcF : {b, c} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses)
    (hadF : {a, d} ∈ F.clauses) (hdega : F.deg a ≤ 3)
    {Cb Cc : Finset α} (hCb : Cb ∈ F.clauses) (hCble : Cb.card ≤ 3)
    (hbCb : b ∈ Cb) (haCb : a ∉ Cb) (hcCb : c ∉ Cb)
    (hCc : Cc ∈ F.clauses) (hCcle : Cc.card ≤ 3)
    (hcCc : c ∈ Cc) (haCc : a ∉ Cc) (hbCc : b ∉ Cc) :
    BranchSpec F .three t
      [ ⟨{b, c, d}, {a}, .zero⟩
      , ⟨{a, c}, {b}, .one⟩
      , ⟨{a, b}, {c}, .one⟩
      , ⟨{a, b, c}, {d}, .zero⟩ ] := by
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := nodup_four hdist
  obtain ⟨haV, hbV⟩ := F.pair_mem_vars habF
  have hcV : c ∈ F.vars := F.clauses_subset _ hbcF (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ hadF (by simp)
  have hne12 : ({a, b} : Finset α) ≠ {a, c} := fun h ↦ by
    have : b ∈ ({a, c} : Finset α) := h ▸ by simp
    simp [hab.symm, hbc] at this
  have hne13 : ({a, b} : Finset α) ≠ {a, d} := fun h ↦ by
    have : b ∈ ({a, d} : Finset α) := h ▸ by simp
    simp [hab.symm, hbd] at this
  have hne23 : ({a, c} : Finset α) ≠ {a, d} := fun h ↦ by
    have : c ∈ ({a, d} : Finset α) := h ▸ by simp
    simp [hac.symm, hcd] at this
  have ha_only : ∀ C ∈ F.clauses, a ∈ C → C = {a, b} ∨ C = {a, c} ∨ C = {a, d} :=
    fun C hC haC ↦
      mem_three_of_deg_three hdega habF (by simp) hacF (by simp) hadF (by simp)
        hne12 hne13 hne23 hC haC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
        (by simp [haV]) (by simp [hab, hac, had])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
    · exact validBranch_one_of_outside_clause haV hcV hbV hab hbc.symm hCb hCble hbCb haCb hcCb
    · exact validBranch_one_of_outside_clause haV hbV hcV hac hbc hCc hCcle hcCc haCc hbCc
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
        (by simp [hdV]) (by simp [had.symm, hbd.symm, hcd.symm])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · by_cases hbγ : b ∈ γ
      · by_cases hcγ : c ∈ γ
        · have hcrit : ∀ C ∈ F.clauses, a ∈ C → C ≠ {a, d} → ∃ z ∈ C, z ≠ a ∧ z ∈ γ :=
            fun C hC haC hne ↦ by
              rcases ha_only C hC haC with rfl | rfl | rfl
              · exact ⟨b, by simp, hab.symm, hbγ⟩
              · exact ⟨c, by simp, hac.symm, hcγ⟩
              · exact (hne rfl).elim
          have hdγ := notMem_of_unique_critical_clause ht hγ haγ hcrit (by simp) had.symm
          refine ⟨⟨{a, b, c}, {d}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr hdγ⟩
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · refine ⟨⟨{a, b}, {c}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr hcγ⟩
          exact pair_subset_of_mem (by assumption) (by assumption)
      · have hcγ : c ∈ γ := hTr.mem_other_of_pair hbcF hbγ
        refine ⟨⟨{a, c}, {b}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr hbγ⟩
        exact pair_subset_of_mem (by assumption) (by assumption)
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      have hcγ : c ∈ γ := hTr.mem_other_of_pair hacF haγ
      have hdγ : d ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits hadF
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
      refine ⟨⟨{b, c, d}, {a}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  · exact pairwise_exclusive_triangle_four (a := a) (b := b) (c := c)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_bcd : ({b, c, d} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hcd]; simp [hbc, hbd]
    have h_abc : ({a, b, c} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hbc]; simp [hab, hac]
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h_ac, h_ab, h_bcd, h_abc] <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(3-t, 3)`: triangle `{a, b}, {b, c}, {a, c}` where each of `a, b, c` has two distinct
outside clauses disjoint from the other two triangle vertices. -/
theorem branchSpec_phi3_t3 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habF : {a, b} ∈ F.clauses) (hbcF : {b, c} ∈ F.clauses) (hacF : {a, c} ∈ F.clauses)
    {Ca₁ Ca₂ Cb₁ Cb₂ Cc₁ Cc₂ : Finset α}
    (hCa₁ : Ca₁ ∈ F.clauses) (hCa₂ : Ca₂ ∈ F.clauses) (hneA : Ca₁ ≠ Ca₂)
    (hCa₁le : Ca₁.card ≤ 3) (hCa₂le : Ca₂.card ≤ 3) (ha1 : a ∈ Ca₁) (ha2 : a ∈ Ca₂)
    (hdisjA₁ : Disjoint Ca₁ {b, c}) (hdisjA₂ : Disjoint Ca₂ {b, c})
    (hCb₁ : Cb₁ ∈ F.clauses) (hCb₂ : Cb₂ ∈ F.clauses) (hneB : Cb₁ ≠ Cb₂)
    (hCb₁le : Cb₁.card ≤ 3) (hCb₂le : Cb₂.card ≤ 3) (hb1 : b ∈ Cb₁) (hb2 : b ∈ Cb₂)
    (hdisjB₁ : Disjoint Cb₁ {a, c}) (hdisjB₂ : Disjoint Cb₂ {a, c})
    (hCc₁ : Cc₁ ∈ F.clauses) (hCc₂ : Cc₂ ∈ F.clauses) (hneC : Cc₁ ≠ Cc₂)
    (hCc₁le : Cc₁.card ≤ 3) (hCc₂le : Cc₂.card ≤ 3) (hc1 : c ∈ Cc₁) (hc2 : c ∈ Cc₂)
    (hdisjC₁ : Disjoint Cc₁ {a, b}) (hdisjC₂ : Disjoint Cc₂ {a, b}) :
    BranchSpec F .three t
      [ ⟨{b, c}, {a}, typeTwoChoice (Ca₁.erase a) (Ca₂.erase a)⟩
      , ⟨{a, c}, {b}, typeTwoChoice (Cb₁.erase b) (Cb₂.erase b)⟩
      , ⟨{a, b}, {c}, typeTwoChoice (Cc₁.erase c) (Cc₂.erase c)⟩
      , ⟨{a, b, c}, ∅, .zero⟩ ] := by
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ hbcF (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl
    · exact validBranch_typeTwo_of_erased (pair_subset_of_mem hbV hcV)
        haV (by simp [hab, hac]) (one_le_card_add_of_mem_left (mem_insert_self _ _))
        hnp hCa₁ hCa₂ hneA hCa₁le hCa₂le ha1 ha2 hdisjA₁ hdisjA₂
    · exact validBranch_typeTwo_of_erased (pair_subset_of_mem haV hcV)
        hbV (by simp [hab.symm, hbc]) (one_le_card_add_of_mem_left (mem_insert_self _ _))
        hnp hCb₁ hCb₂ hneB hCb₁le hCb₂le hb1 hb2 hdisjB₁ hdisjB₂
    · exact validBranch_typeTwo_of_erased (pair_subset_of_mem haV hbV)
        hcV (by simp [hac.symm, hbc.symm]) (one_le_card_add_of_mem_left (mem_insert_self _ _))
        hnp hCc₁ hCc₂ hneC hCc₁le hCc₂le hc1 hc2 hdisjC₁ hdisjC₂
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
        (empty_subset _) (disjoint_empty_right _)
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · by_cases hbγ : b ∈ γ
      · by_cases hcγ : c ∈ γ
        · refine ⟨⟨{a, b, c}, ∅, .zero⟩, by simp, ?_, disjoint_empty_left _⟩
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · refine ⟨⟨{a, b}, {c}, typeTwoChoice (Cc₁.erase c) (Cc₂.erase c)⟩, by simp, ?_,
            disjoint_singleton_left.mpr hcγ⟩
          exact pair_subset_of_mem (by assumption) (by assumption)
      · have hcγ : c ∈ γ := hTr.mem_other_of_pair hbcF hbγ
        refine ⟨⟨{a, c}, {b}, typeTwoChoice (Cb₁.erase b) (Cb₂.erase b)⟩, by simp, ?_,
          disjoint_singleton_left.mpr hbγ⟩
        exact pair_subset_of_mem (by assumption) (by assumption)
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      have hcγ : c ∈ γ := hTr.mem_other_of_pair hacF haγ
      refine ⟨⟨{b, c}, {a}, typeTwoChoice (Ca₁.erase a) (Ca₂.erase a)⟩, by simp, ?_,
        disjoint_singleton_left.mpr haγ⟩
      exact pair_subset_of_mem (by assumption) (by assumption)
  · exact pairwise_exclusive_triangle_four (a := a) (b := b) (c := c)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_abc : ({a, b, c} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hbc]; simp [hab, hac]
    have hleA := phiRatio_typeTwoChoice_le_twoD (Ca₁.erase a) (Ca₂.erase a) .three (-3) (-2)
      ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0)
    have hleB := phiRatio_typeTwoChoice_le_twoD (Cb₁.erase b) (Cb₂.erase b) .three (-3) (-2)
      ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0)
    have hleC := phiRatio_typeTwoChoice_le_twoD (Cc₁.erase c) (Cc₂.erase c) .three (-3) (-2)
      ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0)
    have hdom : 3 * phiRatio .twoD .three (-3) (-2) ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) +
        phiRatio .zero .three (-6) (-3) ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) ≤ 1 := by
      cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
        norm_num [phiRatio_true, phiRatio_false]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Branch.ds_mk, Branch.dt_mk, h_bc, h_ac, h_ab, h_abc, card_singleton, card_empty]
    norm_num at hleA hleB hleC hdom ⊢
    linarith

/-! ### Isolated 2-Clause, Odd `s` (`UpperBounds/threeclauses/phi3_isolated.tex`) -/

/-- Case `P(3-io, 1)` (odd `s`): isolated `{a, b}` disjoint from overlapping `{w, u}, {w, v}`. -/
theorem branchSpec_phi3_io1 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) (hodd : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 ≠ 0)
    {a b w u v : α} (hdist : ([a, b, w, u, v] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hwuF : {w, u} ∈ F.clauses) (hwvF : {w, v} ∈ F.clauses) :
    BranchSpec F .three t [⟨{a}, ∅, .twoO⟩, ⟨{b}, {a}, .twoO⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, haw, hau, hav⟩, ⟨hbw, hbu, hbv⟩, ⟨hwu, hwv⟩, huv⟩ := hdist
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_twoO_of_clauses (by simp [haV]) (empty_subset _) (disjoint_empty_right _)
        (by simp) hnp hwu hwv huv
        hwuF (by simp [haw, hau]) sdiff_empty
        hwvF (by simp [haw, hav]) sdiff_empty
    · exact validBranch_twoO_of_clauses (by simp [hbV]) (by simp [haV])
        (disjoint_singleton.mpr hab.symm) (by simp) hnp hwu hwv huv
        hwuF (by simp [hbw, hbu]) (sdiff_eq_self_of_disjoint (by simp [haw, hau]))
        hwvF (by simp [hbw, hbv]) (sdiff_eq_self_of_disjoint (by simp [haw, hav]))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .twoO⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      exact ⟨⟨{b}, {a}, .twoO⟩, by simp, singleton_subset_iff.mpr hbγ,
        disjoint_singleton_left.mpr haγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · have hbf : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) = false := beq_false_of_ne hodd
    simp [hbf]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(3-io, 2)` and `P(3-ie, 1)`: isolated `{a, b}` disjoint from distinct 2-clauses
`D₁, D₂`, with `deg a ≤ 1`. Valid for BOTH even and odd `s`! -/
theorem branchSpec_phi3_isolated_deg1 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (hnp : F.NoPairInThree)
    {a b : α} (hab : a ≠ b) (habF : {a, b} ∈ F.clauses) (hdega : F.deg a ≤ 1)
    {D₁ D₂ : Finset α} (hD₁ : D₁ ∈ F.twoClauses) (hD₂ : D₂ ∈ F.twoClauses) (hne : D₁ ≠ D₂)
    (hd1 : Disjoint ({a, b} : Finset α) D₁) (hd2 : Disjoint ({a, b} : Finset α) D₂) :
    BranchSpec F .three t
      [⟨{a}, {b}, typeTwoChoice D₁ D₂⟩, ⟨{b}, {a}, typeTwoChoice D₁ D₂⟩] := by
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have ha1 : a ∉ D₁ := Finset.disjoint_left.mp hd1 (by simp)
  have hb1 : b ∉ D₁ := Finset.disjoint_left.mp hd1 (by simp)
  have ha2 : a ∉ D₂ := Finset.disjoint_left.mp hd2 (by simp)
  have hb2 : b ∉ D₂ := Finset.disjoint_left.mp hd2 (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_typeTwo_of_clauses (by simp [haV]) (by simp [hbV])
        (disjoint_singleton.mpr hab) (by simp) hnp
        (twoClauses_of_disj_pos_neg hD₁ (disjoint_singleton_right.mpr ha1)
          (disjoint_singleton_right.mpr hb1))
        (twoClauses_of_disj_pos_neg hD₂ (disjoint_singleton_right.mpr ha2)
          (disjoint_singleton_right.mpr hb2)) hne
    · exact validBranch_typeTwo_of_clauses (by simp [hbV]) (by simp [haV])
        (disjoint_singleton.mpr hab.symm) (by simp) hnp
        (twoClauses_of_disj_pos_neg hD₁ (disjoint_singleton_right.mpr hb1)
          (disjoint_singleton_right.mpr ha1))
        (twoClauses_of_disj_pos_neg hD₂ (disjoint_singleton_right.mpr hb2)
          (disjoint_singleton_right.mpr ha2)) hne
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · have hbγ : b ∉ γ := fun hbγ ↦ notMem_of_forall_mem_exists_other ht hγ (fun C hC haC ↦ by
        rw [eq_of_deg_one_3 hdega habF (by simp) hC haC]
        exact ⟨b, by simp, hab.symm, hbγ⟩) haγ
      exact ⟨⟨{a}, {b}, typeTwoChoice D₁ D₂⟩, by simp, singleton_subset_iff.mpr haγ,
        disjoint_singleton_left.mpr hbγ⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      exact ⟨⟨{b}, {a}, typeTwoChoice D₁ D₂⟩, by simp, singleton_subset_iff.mpr hbγ,
        disjoint_singleton_left.mpr haγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · rcases typeTwoChoice_mem D₁ D₂ with h | h <;> rw [h] <;>
      cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(3-io, 3)` (odd `s`): three pairwise disjoint 2-clauses `{a, b}, {c, d}, {e, f}` and
an outside clause `Ca` on `a` (`b ∉ Ca`, `{c, d} ⊄ Ca`, `{e, f} ⊄ Ca`, `Ca.card ≤ 3`). -/
theorem branchSpec_phi3_io3 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) (hodd : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 ≠ 0)
    {a b c d e f : α} (hdist : ([a, b, c, d, e, f] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses) (hefF : {e, f} ∈ F.clauses)
    {Ca : Finset α} (hCa : Ca ∈ F.clauses) (hCale : Ca.card ≤ 3)
    (haCa : a ∈ Ca) (hbCa : b ∉ Ca)
    (hncd : ¬ ({c, d} : Finset α) ⊆ Ca) (hnef : ¬ ({e, f} : Finset α) ⊆ Ca) :
    BranchSpec F .three t [⟨{a}, ∅, .twoD⟩, ⟨{b}, {a}, .three⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
    ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := hdist
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_twoD_of_clauses (by simp [haV]) (empty_subset _) (disjoint_empty_right _)
        (by simp) hnp hcd hef hce hcf hde hdf
        hcdF (by simp [hac, had]) sdiff_empty
        hefF (by simp [hae, haf]) sdiff_empty
    · by_cases hCa2 : Ca.card ≤ 2
      · rw [validBranch_iff]
        refine ⟨by simp [hbV], by simp [haV], disjoint_singleton.mpr hab.symm, by simp, Or.inl ?_⟩
        refine ⟨Ca \ {a}, mem_restrict_clauses.mpr ⟨Ca, hCa, disjoint_singleton_right.mpr hbCa,
          rfl⟩, ?_⟩
        rw [sdiff_singleton_eq_erase, card_erase_of_mem haCa]; omega
      · have hcd2 : ({c, d} : Finset α) ∈ (F.restrict {b} {a}).twoClauses :=
          twoClauses_of_disj_pos_neg (mem_twoClauses.mpr ⟨hcdF, card_pair hcd⟩)
            (by simp [hbc, hbd]) (by simp [hac, had])
        have hef2 : ({e, f} : Finset α) ∈ (F.restrict {b} {a}).twoClauses :=
          twoClauses_of_disj_pos_neg (mem_twoClauses.mpr ⟨hefF, card_pair hef⟩)
            (by simp [hbe, hbf]) (by simp [hae, haf])
        have hCa2' : Ca \ {a} ∈ (F.restrict {b} {a}).twoClauses := by
          rw [mem_twoClauses]
          refine ⟨mem_restrict_clauses.mpr ⟨Ca, hCa, disjoint_singleton_right.mpr hbCa, rfl⟩, ?_⟩
          rw [sdiff_singleton_eq_erase, card_erase_of_mem haCa]; omega
        have hne_cdef : ({c, d} : Finset α) ≠ {e, f} := fun h ↦ by
          have : c ∈ ({e, f} : Finset α) := h ▸ by simp
          simp [hce, hcf] at this
        have hne_cdCa : ({c, d} : Finset α) ≠ Ca \ {a} := fun h ↦
          hncd (h ▸ sdiff_subset)
        have hne_efCa : ({e, f} : Finset α) ≠ Ca \ {a} := fun h ↦
          hnef (h ▸ sdiff_subset)
        refine validBranch_three_of_clauses (by simp [hbV]) (by simp [haV])
          (disjoint_singleton.mpr hab.symm) (by simp) hnp hcd2 hef2 hCa2'
          hne_cdef hne_cdCa hne_efCa ?_
        intro w ⟨hw1, hw2, _⟩
        simp only [mem_insert, mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;> contradiction
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .twoD⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      exact ⟨⟨{b}, {a}, .three⟩, by simp, singleton_subset_iff.mpr hbγ,
        disjoint_singleton_left.mpr haγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · have hbf : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) = false := beq_false_of_ne hodd
    simp [hbf]
    norm_num [phiRatio_true, phiRatio_false]

/-- Graph trichotomy for three distinct 2-clauses with no common vertex: they contain either a
triangle, a 3-edge path, or one 2-clause disjoint from the other two. -/
theorem three_twoClauses_trichotomy [DecidableEq α] {C₁ C₂ C₃ : Finset α}
    (hc1 : C₁.card = 2) (hc2 : C₂.card = 2) (hc3 : C₃.card = 2)
    (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃) (h23 : C₂ ≠ C₃)
    (hno : ∀ w : α, ¬ (w ∈ C₁ ∧ w ∈ C₂ ∧ w ∈ C₃)) :
    (∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ({a, b} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α)) ∧
      ({b, c} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α)) ∧
      ({a, c} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α))) ∨
    (∃ a b c d : α, ([a, b, c, d] : List α).Nodup ∧
      ({a, b} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α)) ∧
      ({b, c} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α)) ∧
      ({c, d} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α))) ∨
    (∃ A B D : Finset α, A ∈ ({C₁, C₂, C₃} : Finset (Finset α)) ∧
      B ∈ ({C₁, C₂, C₃} : Finset (Finset α)) ∧ D ∈ ({C₁, C₂, C₃} : Finset (Finset α)) ∧
      B ≠ D ∧ Disjoint A B ∧ Disjoint A D) := by
  have hmid : ∀ X Y Z : Finset α,
      ({X, Y, Z} : Finset (Finset α)) = {C₁, C₂, C₃} →
      X.card = 2 → Y.card = 2 → Z.card = 2 →
      X ≠ Y → X ≠ Z → Y ≠ Z →
      (∀ w : α, ¬ (w ∈ X ∧ w ∈ Y ∧ w ∈ Z)) →
      ¬ Disjoint X Y → ¬ Disjoint Y Z →
      (∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ({a, b} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α)) ∧
        ({b, c} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α)) ∧
        ({a, c} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α))) ∨
      (∃ a b c d : α, ([a, b, c, d] : List α).Nodup ∧
        ({a, b} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α)) ∧
        ({b, c} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α)) ∧
        ({c, d} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α))) := by
    intro X Y Z hset hXc hYc hZc hXY hXZ hYZ hno' hnd1 hnd2
    obtain ⟨b, hbX, hbY⟩ := Finset.not_disjoint_iff.mp hnd1
    obtain ⟨c, hcY, hcZ⟩ := Finset.not_disjoint_iff.mp hnd2
    have hbc : b ≠ c := fun h ↦ hno' b ⟨hbX, hbY, h ▸ hcZ⟩
    have hYeq : Y = {b, c} := by
      have hsub : ({b, c} : Finset α) ⊆ Y := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hbc, hYc])).symm
    obtain ⟨a, haX, hab⟩ := Finset.exists_mem_ne (by omega : 1 < X.card) b
    have hXeq : X = {a, b} := by
      have hsub : ({a, b} : Finset α) ⊆ X := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hab, hXc])).symm
    obtain ⟨d, hdZ, hdc⟩ := Finset.exists_mem_ne (by omega : 1 < Z.card) c
    have hZeq : Z = {c, d} := by
      have hsub : ({c, d} : Finset α) ⊆ Z := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hdc.symm, hZc])).symm
    have hac : a ≠ c := fun h ↦ hXY (by rw [hXeq, hYeq, h, pair_comm])
    have hdb : d ≠ b := fun h ↦ hYZ (by rw [hYeq, hZeq, h, pair_comm])
    have hXmem : ({a, b} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α)) := by
      rw [← hset, ← hXeq]; simp
    have hYmem : ({b, c} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α)) := by
      rw [← hset, ← hYeq]; simp
    have hZmem : ({c, d} : Finset α) ∈ ({C₁, C₂, C₃} : Finset (Finset α)) := by
      rw [← hset, ← hZeq]; simp
    by_cases had : a = d
    · subst had
      exact Or.inl ⟨a, b, c, hab, hac, hbc, hXmem, hYmem, pair_comm c a ▸ hZmem⟩
    · refine Or.inr ⟨a, b, c, d, ?_, hXmem, hYmem, hZmem⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨hab, hac, had⟩, ⟨hbc, hdb.symm⟩, hdc.symm⟩
  by_cases hd12 : Disjoint C₁ C₂
  · by_cases hd13 : Disjoint C₁ C₃
    · exact Or.inr (Or.inr ⟨C₁, C₂, C₃, by simp, by simp, by simp, h23, hd12, hd13⟩)
    · by_cases hd23 : Disjoint C₂ C₃
      · exact Or.inr (Or.inr ⟨C₂, C₁, C₃, by simp, by simp, by simp, h13, hd12.symm, hd23⟩)
      · rcases hmid C₁ C₃ C₂ (by ext D; simp; tauto) hc1 hc3 hc2 h13 h12 h23.symm
            (fun w ⟨h1, h3, h2⟩ ↦ hno w ⟨h1, h2, h3⟩) hd13 (fun h ↦ hd23 h.symm) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
  · by_cases hd23 : Disjoint C₂ C₃
    · by_cases hd13 : Disjoint C₁ C₃
      · exact Or.inr (Or.inr ⟨C₃, C₁, C₂, by simp, by simp, by simp, h12, hd13.symm, hd23.symm⟩)
      · rcases hmid C₂ C₁ C₃ (by ext D; simp; tauto) hc2 hc1 hc3 h12.symm h23 h13
            (fun w ⟨h2, h1, h3⟩ ↦ hno w ⟨h1, h2, h3⟩) (fun h ↦ hd12 h.symm) hd13 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · rcases hmid C₁ C₂ C₃ rfl hc1 hc2 hc3 h12 h13 h23 hno hd12 hd23 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)


end Papers.arxiv_2601_04072
