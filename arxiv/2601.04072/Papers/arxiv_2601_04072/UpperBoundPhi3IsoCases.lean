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
public import Papers.arxiv_2601_04072.UpperBoundPhi3Cases

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Even-Deficit Isolated 2-Clause Case Lemmas for Formula Type `3` (`Φ_3`)

This module formalizes the even-`s` isolated 2-clause branching-specification lemmas for monotone
3-CNFs of Type `3` (`UpperBounds/threeclauses/phi3_isolated.tex`, cases `P(3-ie, 2)`–`P(3-ie, 6)`).

## Main results

- `branchSpec_phi3_ie4`, `branchSpec_phi3_ie3_three`, `branchSpec_phi3_ie3_two`,
  `branchSpec_phi3_ie6`, `branchSpec_phi3_ie2_two`, `branchSpec_phi3_ie2_three`,
  `branchSpec_phi3_ie2_ace`, `branchSpec_phi3_ie5`: even-`s` isolated cases.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF

variable {α : Type*}

/-! ### Isolated 2-Clause, Even `s` (`UpperBounds/threeclauses/phi3_isolated.tex`) -/

/-- Case `P(3-ie, 4)` (even `s`): isolated `{a, b}` disjoint from overlapping `{w, u}, {w, v}`,
and an outside clause `Ca` on `a` not containing `w` (`b, w ∉ Ca`, `Ca.card ≤ 3`). -/
theorem branchSpec_phi3_ie4 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b w u v : α} (hdist : ([a, b, w, u, v] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hwuF : {w, u} ∈ F.clauses) (hwvF : {w, v} ∈ F.clauses)
    {Ca : Finset α} (hCa : Ca ∈ F.clauses) (hCale : Ca.card ≤ 3)
    (haCa : a ∈ Ca) (hbCa : b ∉ Ca) (hwCa : w ∉ Ca) :
    BranchSpec F .three t [⟨{a}, ∅, .twoO⟩, ⟨{b}, {a}, .three⟩] := by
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
    · by_cases hCa2 : Ca.card ≤ 2
      · rw [validBranch_iff]
        refine ⟨by simp [hbV], by simp [haV], disjoint_singleton.mpr hab.symm, by simp, Or.inl ?_⟩
        refine ⟨Ca \ {a}, mem_restrict_clauses.mpr ⟨Ca, hCa, disjoint_singleton_right.mpr hbCa,
          rfl⟩, ?_⟩
        rw [sdiff_singleton_eq_erase, card_erase_of_mem haCa]; omega
      · have hwu2 : ({w, u} : Finset α) ∈ (F.restrict {b} {a}).twoClauses :=
          twoClauses_of_disj_pos_neg (mem_twoClauses.mpr ⟨hwuF, card_pair hwu⟩)
            (by simp [hbw, hbu]) (by simp [haw, hau])
        have hwv2 : ({w, v} : Finset α) ∈ (F.restrict {b} {a}).twoClauses :=
          twoClauses_of_disj_pos_neg (mem_twoClauses.mpr ⟨hwvF, card_pair hwv⟩)
            (by simp [hbw, hbv]) (by simp [haw, hav])
        have hCa2' : Ca \ {a} ∈ (F.restrict {b} {a}).twoClauses := by
          rw [mem_twoClauses]
          refine ⟨mem_restrict_clauses.mpr ⟨Ca, hCa, disjoint_singleton_right.mpr hbCa, rfl⟩, ?_⟩
          rw [sdiff_singleton_eq_erase, card_erase_of_mem haCa]; omega
        have hne_wuwv : ({w, u} : Finset α) ≠ {w, v} := fun h ↦ by
          have : u ∈ ({w, v} : Finset α) := h ▸ by simp
          simp [hwu.symm, huv] at this
        have hne_wuCa : ({w, u} : Finset α) ≠ Ca \ {a} := fun h ↦ by
          have : w ∈ Ca \ {a} := h ▸ by simp
          exact hwCa (mem_sdiff.mp this).1
        have hne_wvCa : ({w, v} : Finset α) ≠ Ca \ {a} := fun h ↦ by
          have : w ∈ Ca \ {a} := h ▸ by simp
          exact hwCa (mem_sdiff.mp this).1
        refine validBranch_three_of_clauses (by simp [hbV]) (by simp [haV])
          (disjoint_singleton.mpr hab.symm) (by simp) hnp hwu2 hwv2 hCa2'
          hne_wuwv hne_wuCa hne_wvCa ?_
        intro z ⟨hz1, hz2, hz3⟩
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl
        · exact hwCa (mem_sdiff.mp hz3).1
        · rcases hz2 with rfl | hEq
          · exact hwu rfl
          · exact huv hEq
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .twoO⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      exact ⟨⟨{b}, {a}, .three⟩, by simp, singleton_subset_iff.mpr hbγ,
        disjoint_singleton_left.mpr haγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · simp [heven]
    norm_num [phiRatio_true, phiRatio_false]

private theorem disjoint_pair_of_notMem [DecidableEq α] {γ : Finset α} {x y : α}
    (hx : x ∉ γ) (hy : y ∉ γ) : Disjoint ({x, y} : Finset α) γ := by
  rw [Finset.disjoint_left]; intro z hz1 hz2
  simp only [mem_insert, mem_singleton] at hz1
  rcases hz1 with rfl | rfl <;> contradiction

/-- Case `P(3-ie, 3)` (3-clause variant, even `s`): isolated `{a, b}`, overlapping
`{w, u}, {w, v}`, and 3-clause `{a, w, x}`. -/
theorem branchSpec_phi3_ie3_three [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b w u v x : α} (hdist : ([a, b, w, u, v, x] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hwuF : {w, u} ∈ F.clauses) (hwvF : {w, v} ∈ F.clauses)
    (hawxF : {a, w, x} ∈ F.clauses) :
    BranchSpec F .three t
      [⟨{a}, ∅, .twoO⟩, ⟨{b, w}, {a}, .zero⟩, ⟨{b, u, v, x}, {a, w}, .zero⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, haw, hau, hav, hax⟩, ⟨hbw, hbu, hbv, hbx⟩,
    ⟨hwu, hwv, hwx⟩, ⟨huv, hux⟩, hvx⟩ := hdist
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hwV : w ∈ F.vars := F.clauses_subset _ hwuF (by simp)
  have huV : u ∈ F.vars := F.clauses_subset _ hwuF (by simp)
  have hvV : v ∈ F.vars := F.clauses_subset _ hwvF (by simp)
  have hxV : x ∈ F.vars := F.clauses_subset _ hawxF (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · exact validBranch_twoO_of_clauses (by simp [haV]) (empty_subset _) (disjoint_empty_right _)
        (by simp) hnp hwu hwv huv
        hwuF (by simp [haw, hau]) sdiff_empty
        hwvF (by simp [haw, hav]) sdiff_empty
    · exact validBranch_zero
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;>
          assumption)
        (by simp [haV]) (by simp [hab, haw])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
    · exact validBranch_zero
        (by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption)
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;>
          assumption)
        (by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl | rfl | rfl <;> rcases hz2 with rfl | rfl <;>
            contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .twoO⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      by_cases hwγ : w ∈ γ
      · refine ⟨⟨{b, w}, {a}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · have huγ : u ∈ γ := hTr.mem_other_of_pair hwuF hwγ
        have hvγ : v ∈ γ := hTr.mem_other_of_pair hwvF hwγ
        have hxγ : x ∈ γ := hTr.mem_third_of_triple hawxF haγ hwγ
        refine ⟨⟨{b, u, v, x}, {a, w}, .zero⟩, by simp, ?_, ?_⟩
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · exact disjoint_pair_of_notMem (by assumption) (by assumption)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    exact ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := w) (by simp) (by simp)⟩
  · have h_bw : ({b, w} : Finset α).card = 2 := card_pair hbw
    have h_aw : ({a, w} : Finset α).card = 2 := card_pair haw
    have h_buvx : ({b, u, v, x} : Finset α).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hvx]
      · simp [huv, hux]
      · simp [hbu, hbv, hbx]
    simp [heven, h_bw, h_aw, h_buvx]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(3-ie, 3)` (2-clause variant, even `s`): isolated `{a, b}`, overlapping
`{w, u}, {w, v}`, and 2-clause `{a, w}`. -/
theorem branchSpec_phi3_ie3_two [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b w u v : α} (hdist : ([a, b, w, u, v] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hwuF : {w, u} ∈ F.clauses) (hwvF : {w, v} ∈ F.clauses)
    (hawF : {a, w} ∈ F.clauses) :
    BranchSpec F .three t [⟨{a}, ∅, .twoO⟩, ⟨{b, w}, {a}, .zero⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, haw, hau, hav⟩, ⟨hbw, hbu, hbv⟩, ⟨hwu, hwv⟩, huv⟩ := hdist
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hwV : w ∈ F.vars := F.clauses_subset _ hwuF (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_twoO_of_clauses (by simp [haV]) (empty_subset _) (disjoint_empty_right _)
        (by simp) hnp hwu hwv huv
        hwuF (by simp [haw, hau]) sdiff_empty
        hwvF (by simp [haw, hav]) sdiff_empty
    · exact validBranch_zero
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;>
          assumption)
        (by simp [haV]) (by simp [hab, haw])
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .twoO⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      have hwγ : w ∈ γ := hTr.mem_other_of_pair hawF haγ
      refine ⟨⟨{b, w}, {a}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · have h_bw : ({b, w} : Finset α).card = 2 := card_pair hbw
    simp [heven, h_bw]
    norm_num [phiRatio_true, phiRatio_false]

private theorem validBranch_one_pair_single_of_disj [DecidableEq α] {F : MonotoneCNF α}
    {x y z u v : α}
    (hxV : x ∈ F.vars) (hyV : y ∈ F.vars) (hzV : z ∈ F.vars)
    (hxz : x ≠ z) (hyz : y ≠ z) (huv : u ≠ v)
    (huvF : {u, v} ∈ F.clauses)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hzu : z ≠ u) (hzv : z ≠ v) :
    ValidBranch F ⟨{x, y}, {z}, .one⟩ := by
  refine validBranch_one_of_clause
    (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;>
      assumption)
    (by simp [hzV]) (by simp [hxz.symm, hyz.symm])
    (one_le_card_add_of_mem_left (mem_insert_self _ _)) huvF
    (by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [mem_insert, mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;> contradiction) ?_
  rw [sdiff_eq_self_of_disjoint (by simp [hzu, hzv]), card_pair huv]

private theorem nodup_six {a b c d e f : α} (hdist : ([a, b, c, d, e, f] : List α).Nodup) :
    ((a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) ∧
      (c ≠ d ∧ c ≠ e ∧ c ≠ f) ∧ (d ≠ e ∧ d ≠ f) ∧ e ≠ f) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  exact hdist

/-- Case `P(3-ie, 6)` (even `s`): three pairwise disjoint 2-clauses `{a, b}, {c, d}, {e, f}` and
two distinct outside clauses `Ca₁, Ca₂` on `a` (`b ∉ Caᵢ`, `{c, d}, {e, f} ⊄ Caᵢ`). -/
theorem branchSpec_phi3_ie6 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d e f : α} (hdist : ([a, b, c, d, e, f] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses) (hefF : {e, f} ∈ F.clauses)
    {Ca₁ Ca₂ : Finset α} (hCa₁ : Ca₁ ∈ F.clauses) (hCa₂ : Ca₂ ∈ F.clauses) (hne12 : Ca₁ ≠ Ca₂)
    (hCa₁le : Ca₁.card ≤ 3) (hCa₂le : Ca₂.card ≤ 3)
    (ha1 : a ∈ Ca₁) (ha2 : a ∈ Ca₂) (hb1 : b ∉ Ca₁) (hb2 : b ∉ Ca₂)
    (hncd1 : ¬ ({c, d} : Finset α) ⊆ Ca₁) (hnef1 : ¬ ({e, f} : Finset α) ⊆ Ca₁)
    (hncd2 : ¬ ({c, d} : Finset α) ⊆ Ca₂) (hnef2 : ¬ ({e, f} : Finset α) ⊆ Ca₂) :
    BranchSpec F .three t [⟨{a}, ∅, .twoD⟩, ⟨{b}, {a}, .four⟩] := by
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
    ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := nodup_six hdist
  obtain ⟨haV, hbV⟩ := F.pair_mem_vars habF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_twoD_of_clauses (by simp [haV]) (empty_subset _) (disjoint_empty_right _)
        (by simp) hnp hcd hef hce hcf hde hdf
        hcdF (by simp [hac, had]) sdiff_empty
        hefF (by simp [hae, haf]) sdiff_empty
    · by_cases hc1 : Ca₁.card ≤ 2
      · rw [validBranch_iff]
        refine ⟨by simp [hbV], by simp [haV], disjoint_singleton.mpr hab.symm, by simp, Or.inl ?_⟩
        refine ⟨Ca₁ \ {a}, mem_restrict_clauses.mpr ⟨Ca₁, hCa₁, disjoint_singleton_right.mpr hb1,
          rfl⟩, ?_⟩
        rw [sdiff_singleton_eq_erase, card_erase_of_mem ha1]; omega
      · by_cases hc2 : Ca₂.card ≤ 2
        · rw [validBranch_iff]
          refine ⟨by simp [hbV], by simp [haV], disjoint_singleton.mpr hab.symm, by simp, Or.inl ?_⟩
          refine ⟨Ca₂ \ {a}, mem_restrict_clauses.mpr ⟨Ca₂, hCa₂, disjoint_singleton_right.mpr hb2,
            rfl⟩, ?_⟩
          rw [sdiff_singleton_eq_erase, card_erase_of_mem ha2]; omega
        · have hcd2 : ({c, d} : Finset α) ∈ (F.restrict {b} {a}).twoClauses :=
            twoClauses_of_disj_pos_neg (mem_twoClauses.mpr ⟨hcdF, card_pair hcd⟩)
              (by simp [hbc, hbd]) (by simp [hac, had])
          have hef2 : ({e, f} : Finset α) ∈ (F.restrict {b} {a}).twoClauses :=
            twoClauses_of_disj_pos_neg (mem_twoClauses.mpr ⟨hefF, card_pair hef⟩)
              (by simp [hbe, hbf]) (by simp [hae, haf])
          have h12' : Ca₁ \ {a} ∈ (F.restrict {b} {a}).twoClauses := by
            rw [mem_twoClauses]
            refine ⟨mem_restrict_clauses.mpr ⟨Ca₁, hCa₁, disjoint_singleton_right.mpr hb1, rfl⟩, ?_⟩
            rw [sdiff_singleton_eq_erase, card_erase_of_mem ha1]; omega
          have h22' : Ca₂ \ {a} ∈ (F.restrict {b} {a}).twoClauses := by
            rw [mem_twoClauses]
            refine ⟨mem_restrict_clauses.mpr ⟨Ca₂, hCa₂, disjoint_singleton_right.mpr hb2, rfl⟩, ?_⟩
            rw [sdiff_singleton_eq_erase, card_erase_of_mem ha2]; omega
          have hne_cdef : ({c, d} : Finset α) ≠ {e, f} := fun h ↦ by
            have : c ∈ ({e, f} : Finset α) := h ▸ by simp
            simp [hce, hcf] at this
          have hne_12 : Ca₁ \ {a} ≠ Ca₂ \ {a} := fun heq ↦ by
            rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase] at heq
            exact hne12 (by rw [← insert_erase ha1, ← insert_erase ha2, heq])
          exact validBranch_four_of_clauses (by simp [hbV]) (by simp [haV])
            (disjoint_singleton.mpr hab.symm) (by simp) hnp hcd2 hef2 h12' h22'
            hne_cdef
            (fun h ↦ hncd1 (h ▸ sdiff_subset))
            (fun h ↦ hncd2 (h ▸ sdiff_subset))
            (fun h ↦ hnef1 (h ▸ sdiff_subset))
            (fun h ↦ hnef2 (h ▸ sdiff_subset))
            hne_12
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .twoD⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      exact ⟨⟨{b}, {a}, .four⟩, by simp, singleton_subset_iff.mpr hbγ,
        disjoint_singleton_left.mpr haγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · simp [heven]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(3-ie, 2)` (2-clause variant, even `s`): three pairwise disjoint 2-clauses
`{a, b}, {c, d}, {e, f}` plus 2-clause `{a, c}`. -/
theorem branchSpec_phi3_ie2_two [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d e f : α} (hdist : ([a, b, c, d, e, f] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses) (hefF : {e, f} ∈ F.clauses)
    (hacF : {a, c} ∈ F.clauses) :
    BranchSpec F .three t [⟨{a}, ∅, .twoD⟩, ⟨{b, c}, {a}, .one⟩] := by
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
    ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := nodup_six hdist
  obtain ⟨haV, hbV⟩ := F.pair_mem_vars habF
  have hcV : c ∈ F.vars := F.clauses_subset _ hcdF (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_twoD_of_clauses (by simp [haV]) (empty_subset _) (disjoint_empty_right _)
        (by simp) hnp hcd hef hce hcf hde hdf
        hcdF (by simp [hac, had]) sdiff_empty
        hefF (by simp [hae, haf]) sdiff_empty
    · exact validBranch_one_pair_single_of_disj hbV hcV haV hab.symm hac.symm hef hefF
        hbe.symm hce.symm hbf.symm hcf.symm hae haf
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .twoD⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      have hcγ : c ∈ γ := hTr.mem_other_of_pair hacF haγ
      refine ⟨⟨{b, c}, {a}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    simp [heven, h_bc]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(3-ie, 2)` (3-clause outside-vertex variant, even `s`): three pairwise disjoint
2-clauses `{a, b}, {c, d}, {e, f}` and 3-clause `{a, c, x}` with `x ∉ {a, b, c, d, e, f}`. -/
theorem branchSpec_phi3_ie2_three [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d e f x : α} (hdist : ([a, b, c, d, e, f, x] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses) (hefF : {e, f} ∈ F.clauses)
    (hacxF : {a, c, x} ∈ F.clauses) :
    BranchSpec F .three t
      [⟨{a}, ∅, .twoD⟩, ⟨{b, c}, {a}, .one⟩, ⟨{b, d, x}, {a, c}, .one⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had, hae, haf, hax⟩, ⟨hbc, hbd, hbe, hbf, hbx⟩,
    ⟨hcd, hce, hcf, hcx⟩, ⟨hde, hdf, hdx⟩, ⟨hef, hex⟩, hfx⟩ := hdist
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ hcdF (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ hcdF (by simp)
  have hxV : x ∈ F.vars := F.clauses_subset _ hacxF (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · exact validBranch_twoD_of_clauses (by simp [haV]) (empty_subset _) (disjoint_empty_right _)
        (by simp) hnp hcd hef hce hcf hde hdf
        hcdF (by simp [hac, had]) sdiff_empty
        hefF (by simp [hae, haf]) sdiff_empty
    · exact validBranch_one_pair_single_of_disj hbV hcV haV hab.symm hac.symm hef hefF
        hbe.symm hce.symm hbf.symm hcf.symm hae haf
    · refine validBranch_one_of_clause
        (by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption)
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;>
          assumption)
        (by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with rfl | rfl <;>
            contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hefF
        (by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl | rfl <;>
            contradiction) ?_
      rw [sdiff_eq_self_of_disjoint (by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
          contradiction), card_pair hef]
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .twoD⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      by_cases hcγ : c ∈ γ
      · refine ⟨⟨{b, c}, {a}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · have hdγ : d ∈ γ := hTr.mem_other_of_pair hcdF hcγ
        have hxγ : x ∈ γ := by
          obtain ⟨z, hzγ, hzC⟩ := hTr.hits hacxF
          simp only [mem_insert, mem_singleton] at hzC
          rcases hzC with rfl | rfl | rfl <;> first | contradiction | exact hzγ
        refine ⟨⟨{b, d, x}, {a, c}, .one⟩, by simp, ?_, ?_⟩
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · exact disjoint_pair_of_notMem (by assumption) (by assumption)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    exact ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := c) (by simp) (by simp)⟩
  · have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_bdx : ({b, d, x} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hdx]; simp [hbd, hbx]
    simp [heven, h_bc, h_ac, h_bdx]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(3-ie, 2)` (3-clause transversal `{a, c, e}` variant, even `s`): three pairwise
disjoint 2-clauses `{a, b}, {c, d}, {e, f}`, 3-clause `{a, c, e}`, and `deg a ≤ 2`. -/
theorem branchSpec_phi3_ie2_ace [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d e f : α} (hdist : ([a, b, c, d, e, f] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses) (hefF : {e, f} ∈ F.clauses)
    (haceF : {a, c, e} ∈ F.clauses) (hdega : F.deg a ≤ 2) :
    BranchSpec F .three t
      [ ⟨{a, c}, {b}, .one⟩
      , ⟨{a, d}, {c}, .one⟩
      , ⟨{b, c}, {a}, .one⟩
      , ⟨{b, d, e}, {a, c}, .zero⟩ ] := by
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
    ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := nodup_six hdist
  obtain ⟨haV, hbV⟩ := F.pair_mem_vars habF
  have hcV : c ∈ F.vars := F.clauses_subset _ hcdF (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ hcdF (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ hefF (by simp)
  have hne_a : ({a, b} : Finset α) ≠ {a, c, e} := fun h ↦ by
    have : b ∈ ({a, c, e} : Finset α) := h ▸ by simp
    simp [hab.symm, hbc, hbe] at this
  have ha_only : ∀ C ∈ F.clauses, a ∈ C → C = {a, b} ∨ C = {a, c, e} := fun C hC haC ↦
    mem_two_of_deg_two hdega habF (by simp) haceF (by simp) hne_a hC haC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl
    · refine validBranch_one_of_clause
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;>
          assumption)
        (by simp [hbV]) (by simp [hab.symm, hbc])
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hefF
        (by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
            contradiction) ?_
      rw [sdiff_eq_self_of_disjoint (by simp [hbe, hbf]), card_pair hef]
    · refine validBranch_one_of_clause
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;>
          assumption)
        (by simp [hcV]) (by simp [hac.symm, hcd])
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hefF
        (by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
            contradiction) ?_
      rw [sdiff_eq_self_of_disjoint (by simp [hce, hcf]), card_pair hef]
    · exact validBranch_one_pair_single_of_disj hbV hcV haV hab.symm hac.symm hef hefF
        hbe.symm hce.symm hbf.symm hcf.symm hae haf
    · exact validBranch_zero
        (by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption)
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;>
          assumption)
        (by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with rfl | rfl <;>
            contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ <;> by_cases hcγ : c ∈ γ
    · have hbγ : b ∉ γ := fun hbγ ↦ notMem_of_forall_mem_exists_other ht hγ (fun C hC haC ↦ by
        rcases ha_only C hC haC with rfl | rfl
        · exact ⟨b, by simp, hab.symm, hbγ⟩
        · exact ⟨c, by simp, hac.symm, hcγ⟩) haγ
      refine ⟨⟨{a, c}, {b}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr hbγ⟩
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · have hdγ : d ∈ γ := hTr.mem_other_of_pair hcdF hcγ
      refine ⟨⟨{a, d}, {c}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr hcγ⟩
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      refine ⟨⟨{b, c}, {a}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      have hdγ : d ∈ γ := hTr.mem_other_of_pair hcdF hcγ
      have heγ : e ∈ γ := by
        obtain ⟨z, hzγ, hzC⟩ := hTr.hits haceF
        simp only [mem_insert, mem_singleton] at hzC
        rcases hzC with rfl | rfl | rfl <;> first | contradiction | exact hzγ
      refine ⟨⟨{b, d, e}, {a, c}, .zero⟩, by simp, ?_, ?_⟩
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · exact disjoint_pair_of_notMem (by assumption) (by assumption)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    exact ⟨⟨Branch.exclusive_left (x := c) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := c) (by simp) (by simp)⟩
  · have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_ad : ({a, d} : Finset α).card = 2 := card_pair had
    have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_bde : ({b, d, e} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hde]; simp [hbd, hbe]
    simp [heven, h_ac, h_ad, h_bc, h_bde]
    norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(3-ie, 5)` (even `s`): three pairwise disjoint 2-clauses `{a, b}, {c, d}, {e, f}`,
outside 3-clauses `Ca` on `a` and `Cc` on `c` with `Ca.erase a ≠ Cc.erase c` and both disjoint
from `{a, b, c, d, e, f}`. -/
theorem branchSpec_phi3_ie5 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) (heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0)
    {a b c d e f : α} (hdist : ([a, b, c, d, e, f] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses) (hefF : {e, f} ∈ F.clauses)
    {Ca Cc : Finset α} (hCa : Ca ∈ F.clauses) (hCc : Cc ∈ F.clauses)
    (hCa3 : Ca.card = 3) (hCc3 : Cc.card = 3) (haCa : a ∈ Ca) (hcCc : c ∈ Cc)
    (hdisjA : Disjoint (Ca.erase a) {a, b, c, d, e, f})
    (hdisjC : Disjoint (Cc.erase c) {a, b, c, d, e, f})
    (hneAC : Ca.erase a ≠ Cc.erase c) :
    BranchSpec F .three t
      [⟨{a}, ∅, .twoD⟩, ⟨{b, c}, {a}, .twoD⟩, ⟨{b, d}, {a, c}, .three⟩] := by
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
    ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := nodup_six hdist
  obtain ⟨haV, hbV⟩ := F.pair_mem_vars habF
  have hcV : c ∈ F.vars := F.clauses_subset _ hcdF (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ hcdF (by simp)
  have hnotA : ∀ z ∈ ({b, c, d, e, f} : Finset α), z ∉ Ca := fun z hz hzCa ↦ by
    have hza : z ≠ a := by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm (by assumption)
    exact Finset.disjoint_left.mp hdisjA (mem_erase.mpr ⟨hza, hzCa⟩) (by
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp)
  have hnotC : ∀ z ∈ ({a, b, d, e, f} : Finset α), z ∉ Cc := fun z hz hzCc ↦ by
    have hzc : z ≠ c := by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact hac
      · exact hbc
      · exact hcd.symm
      · exact hce.symm
      · exact hcf.symm
    exact Finset.disjoint_left.mp hdisjC (mem_erase.mpr ⟨hzc, hzCc⟩) (by
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp)
  have hPa_card : (Ca.erase a).card = 2 := by rw [card_erase_of_mem haCa, hCa3]
  have hPc_card : (Cc.erase c).card = 2 := by rw [card_erase_of_mem hcCc, hCc3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · exact validBranch_twoD_of_clauses (by simp [haV]) (empty_subset _) (disjoint_empty_right _)
        (by simp) hnp hcd hef hce hcf hde hdf
        hcdF (by simp [hac, had]) sdiff_empty
        hefF (by simp [hae, haf]) sdiff_empty
    · have hef2 : ({e, f} : Finset α) ∈ (F.restrict {b, c} {a}).twoClauses :=
        twoClauses_of_disj_pos_neg (mem_twoClauses.mpr ⟨hefF, card_pair hef⟩)
          (by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            simp only [mem_insert, mem_singleton] at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
              contradiction)
          (by simp [hae, haf])
      have hPa2 : Ca.erase a ∈ (F.restrict {b, c} {a}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨Ca, hCa, (by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with rfl | rfl
          · exact hnotA z (by simp) hz1
          · exact hnotA z (by simp) hz1), sdiff_singleton_eq_erase a Ca⟩, hPa_card⟩
      have hdisj_ef_Pa : Disjoint ({e, f} : Finset α) (Ca.erase a) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact Finset.disjoint_left.mp hdisjA hz2 (by
          simp only [mem_insert, mem_singleton] at hz1 ⊢
          rcases hz1 with rfl | rfl <;> simp)
      have hne_ef_Pa : ({e, f} : Finset α) ≠ Ca.erase a := fun h ↦
        Finset.disjoint_left.mp hdisj_ef_Pa (by simp : e ∈ ({e, f} : Finset α)) (h ▸ by simp)
      have hvb := validBranch_typeTwo_of_clauses
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;>
          assumption)
        (by simp [haV]) (by simp [hab, hac])
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hnp hef2 hPa2 hne_ef_Pa
      simpa [typeTwoChoice_eq_twoD hdisj_ef_Pa] using hvb
    · have hef2 : ({e, f} : Finset α) ∈ (F.restrict {b, d} {a, c}).twoClauses :=
        twoClauses_of_disj_pos_neg (mem_twoClauses.mpr ⟨hefF, card_pair hef⟩)
          (by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            simp only [mem_insert, mem_singleton] at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
              contradiction)
          (by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            simp only [mem_insert, mem_singleton] at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
              contradiction)
      have hPa2 : Ca.erase a ∈ (F.restrict {b, d} {a, c}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨Ca, hCa, (by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with rfl | rfl
          · exact hnotA z (by simp) hz1
          · exact hnotA z (by simp) hz1), (by
          ext z; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
          exact ⟨fun ⟨hz, hna, _⟩ ↦ ⟨hna, hz⟩,
            fun ⟨hna, hz⟩ ↦ ⟨hz, hna, fun h ↦ hnotA c (by simp) (h ▸ hz)⟩⟩)⟩, hPa_card⟩
      have hPc2 : Cc.erase c ∈ (F.restrict {b, d} {a, c}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨Cc, hCc, (by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with rfl | rfl
          · exact hnotC z (by simp) hz1
          · exact hnotC z (by simp) hz1), (by
          ext z; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
          exact ⟨fun ⟨hz, _, hnc⟩ ↦ ⟨hnc, hz⟩,
            fun ⟨hnc, hz⟩ ↦ ⟨hz, fun h ↦ hnotC a (by simp) (h ▸ hz), hnc⟩⟩)⟩, hPc_card⟩
      have hdisj_ef_Pa : Disjoint ({e, f} : Finset α) (Ca.erase a) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact Finset.disjoint_left.mp hdisjA hz2 (by
          simp only [mem_insert, mem_singleton] at hz1 ⊢
          rcases hz1 with rfl | rfl <;> simp)
      have hdisj_ef_Pc : Disjoint ({e, f} : Finset α) (Cc.erase c) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact Finset.disjoint_left.mp hdisjC hz2 (by
          simp only [mem_insert, mem_singleton] at hz1 ⊢
          rcases hz1 with rfl | rfl <;> simp)
      have hne_ef_Pa : ({e, f} : Finset α) ≠ Ca.erase a := fun h ↦
        Finset.disjoint_left.mp hdisj_ef_Pa (by simp : e ∈ ({e, f} : Finset α)) (h ▸ by simp)
      have hne_ef_Pc : ({e, f} : Finset α) ≠ Cc.erase c := fun h ↦
        Finset.disjoint_left.mp hdisj_ef_Pc (by simp : e ∈ ({e, f} : Finset α)) (h ▸ by simp)
      refine validBranch_three_of_clauses
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;>
          assumption)
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;>
          assumption)
        (by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
            contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hnp
        hef2 hPa2 hPc2 hne_ef_Pa hne_ef_Pc hneAC ?_
      intro w ⟨hw1, hw2, _⟩
      exact Finset.disjoint_left.mp hdisj_ef_Pa hw1 hw2
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .twoD⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      by_cases hcγ : c ∈ γ
      · refine ⟨⟨{b, c}, {a}, .twoD⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · have hdγ : d ∈ γ := hTr.mem_other_of_pair hcdF hcγ
        refine ⟨⟨{b, d}, {a, c}, .three⟩, by simp, ?_, ?_⟩
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · exact disjoint_pair_of_notMem (by assumption) (by assumption)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    exact ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := c) (by simp) (by simp)⟩
  · have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_bd : ({b, d} : Finset α).card = 2 := card_pair hbd
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    simp [heven, h_bc, h_bd, h_ac]
    norm_num [phiRatio_true, phiRatio_false]

end Papers.arxiv_2601_04072
