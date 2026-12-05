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
public import Papers.arxiv_2601_04072.UpperBoundPhi2oCases

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Computable Branching Selector for Formula Type `2o` (`Φ_{2o}`)

This module defines the computable branching/promotion selector `selectActionPhi2o`
(`UpperBounds/twooverlapping/phi2o.tex`) and proves its full `BranchActionSpec` soundness
certificate for both odd and even deficit `s`.

## Main definitions

- `selectActionPhi2o`: computable branching/promotion selector for cleaned monotone 3-CNFs in
  family `2o`.

## Main results

- `selectActionPhi2o_spec`: full `BranchActionSpec` soundness certificate for Type `2o`.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF

variable {α : Type*}

/-- Computable branching/promotion selector for a cleaned monotone 3-CNF `F` of Type `2o`
(`UpperBounds/twooverlapping/phi2o.tex`), parameterized by `isEven = ((3t - n) % 2 == 0)`. -/
def selectActionPhi2o [LinearOrder α] (F : MonotoneCNF α) (isEven : Bool) : BranchAction α :=
  match findTriple F.vars fun a b c ↦
      decide (b < c ∧ a ≠ b ∧ a ≠ c ∧ {a, b} ∈ F.clauses ∧ {a, c} ∈ F.clauses) with
  | none => .branch []
  | some (a, b, c) =>
    if !isEven then
      .branch [⟨{a}, ∅, .zero⟩, ⟨{b, c}, {a}, .zero⟩]
    else if (findPair F.vars fun u v ↦
        decide (u < v ∧ u ≠ a ∧ v ≠ a ∧ {u, v} ∈ F.clauses)).isSome then
      .promote .three
    else if 3 ≤ F.deg a then
      .branch [⟨{a}, ∅, .zero⟩, ⟨{b, c}, {a}, .one⟩]
    else if 4 ≤ F.deg b then
      .branch [⟨{b}, ∅, .one⟩, ⟨{a}, {b}, .three⟩]
    else if 4 ≤ F.deg c then
      .branch [⟨{c}, ∅, .one⟩, ⟨{a}, {c}, .three⟩]
    else if F.deg b = 1 then
      .branch [⟨{a}, {b}, .zero⟩, ⟨{b, c}, {a}, .zero⟩]
    else if F.deg c = 1 then
      .branch [⟨{a}, {c}, .zero⟩, ⟨{c, b}, {a}, .zero⟩]
    else if 2 ≤ F.codeg b c then
      match findPair F.vars fun d e ↦
          decide (d < e ∧ d ∉ ({a, b, c} : Finset α) ∧ e ∉ ({a, b, c} : Finset α) ∧
            {b, c, d} ∈ F.clauses ∧ {b, c, e} ∈ F.clauses) with
      | some (d, e) =>
        .branch [⟨{a, d, e}, {b, c}, .zero⟩, ⟨{a, c}, {b}, .zero⟩,
          ⟨{a, b}, {c}, .zero⟩, ⟨{b, c}, {a}, .zero⟩]
      | none => .branch []
    else if F.codeg b c = 1 then
      match findFinset F.vars fun d ↦
          decide (d ∉ ({a, b, c} : Finset α) ∧ {b, c, d} ∈ F.clauses) with
      | none => .branch []
      | some d =>
        if F.deg b = 3 ∧ F.deg c = 3 then
          match findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b} ∧ C ≠ {b, c, d}) with
          | some Cb =>
            if d ∈ Cb then
              .branch [⟨{a, b}, {c}, .zero⟩, ⟨{b, c}, {a}, .zero⟩, ⟨{a}, {b}, .twoO⟩]
            else
              .branch [⟨{a, b}, {c}, .one⟩, ⟨{a, c}, {b}, .one⟩,
                ⟨{a, d}, {b, c}, .one⟩, ⟨{b, c}, {a}, .zero⟩]
          | none => .branch []
        else if F.deg b = 3 then
          match findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b} ∧ C ≠ {b, c, d}) with
          | some Cb =>
            if d ∈ Cb then
              .branch [⟨{a, b}, {c}, .zero⟩, ⟨{b, c}, {a}, .zero⟩, ⟨{a}, {b}, .twoO⟩]
            else
              .branch [⟨{b, c}, {a}, .zero⟩, ⟨{a, d}, {b, c}, .one⟩,
                ⟨{a, c}, {b, d}, .one⟩, ⟨{a, b}, {c}, .zero⟩]
          | none => .branch []
        else if F.deg c = 3 then
          match findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {a, c} ∧ C ≠ {b, c, d}) with
          | some Cc =>
            if d ∈ Cc then
              .branch [⟨{a, c}, {b}, .zero⟩, ⟨{c, b}, {a}, .zero⟩, ⟨{a}, {c}, .twoO⟩]
            else
              .branch [⟨{c, b}, {a}, .zero⟩, ⟨{a, d}, {c, b}, .one⟩,
                ⟨{a, b}, {c, d}, .one⟩, ⟨{a, c}, {b}, .zero⟩]
          | none => .branch []
        else if F.deg d = 1 then
          .branch [⟨{a, d}, {b, c}, .zero⟩, ⟨{a, c}, {b, d}, .zero⟩,
            ⟨{a, b}, {c, d}, .zero⟩, ⟨{b, c}, {a, d}, .zero⟩]
        else
          .branch [⟨{a, d}, {b, c}, .zero⟩, ⟨{a, c}, {b, d}, .one⟩,
            ⟨{a, b}, {c, d}, .one⟩, ⟨{b, c}, {a}, .zero⟩]
    else if F.deg b = 3 then
      match findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b}) with
      | none => .branch []
      | some Cb₁ =>
        match findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b} ∧ C ≠ Cb₁) with
        | none => .branch []
        | some Cb₂ =>
          let j := typeTwoChoice (Cb₁.erase b) (Cb₂.erase b)
          .branch [⟨{a}, {b}, j⟩, ⟨{a, b}, {c}, .one⟩, ⟨{b, c}, {a}, .zero⟩]
    else if F.deg c = 3 then
      match findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {a, c}) with
      | none => .branch []
      | some Cc₁ =>
        match findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {a, c} ∧ C ≠ Cc₁) with
        | none => .branch []
        | some Cc₂ =>
          let j := typeTwoChoice (Cc₁.erase c) (Cc₂.erase c)
          .branch [⟨{a}, {c}, j⟩, ⟨{a, c}, {b}, .one⟩, ⟨{c, b}, {a}, .zero⟩]
    else
      match findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b}) with
      | none => .branch []
      | some Cb =>
        match twoElems (Cb.erase b) with
        | some (d, e) =>
          .branch [⟨{a}, {b}, .one⟩, ⟨{a, b}, {c, d, e}, .one⟩, ⟨{b, c}, {a}, .zero⟩]
        | none => .branch []

private theorem exists_third_clause_of_deg_ge3 [DecidableEq α] {F : MonotoneCNF α}
    {x : α} (hdeg : 3 ≤ F.deg x) (C₁ C₂ : Finset α) :
    ∃ C ∈ F.clauses, x ∈ C ∧ C ≠ C₁ ∧ C ≠ C₂ := by
  by_contra hall; push Not at hall
  have hsub : (F.clauses.filter fun C ↦ x ∈ C) ⊆ {C₁, C₂} := by
    intro C hC; rw [mem_filter] at hC
    simp only [mem_insert, mem_singleton]
    by_cases h1 : C = C₁
    · exact Or.inl h1
    · exact Or.inr (hall C hC.1 hC.2 h1)
  have hle := (card_le_card hsub).trans card_le_two
  rw [← deg_eq] at hle; omega

private theorem exists_three_outside_of_deg_ge4 [DecidableEq α] {F : MonotoneCNF α}
    {x : α} (hdeg : 4 ≤ F.deg x) (C₀ : Finset α) :
    ∃ C₁ C₂ C₃ : Finset α,
      C₁ ∈ F.clauses ∧ C₂ ∈ F.clauses ∧ C₃ ∈ F.clauses ∧
      x ∈ C₁ ∧ x ∈ C₂ ∧ x ∈ C₃ ∧
      C₁ ≠ C₀ ∧ C₂ ≠ C₀ ∧ C₃ ≠ C₀ ∧ C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃ := by
  have hcard : 3 ≤ ((F.clauses.filter fun C ↦ x ∈ C).erase C₀).card := by
    have hle := card_erase_le (s := F.clauses.filter fun C ↦ x ∈ C) (a := C₀)
    by_cases hmem : C₀ ∈ F.clauses.filter fun C ↦ x ∈ C
    · rw [card_erase_of_mem hmem, ← deg_eq]; omega
    · rw [erase_eq_of_notMem hmem, ← deg_eq]; omega
  obtain ⟨S, hSsub, hS3⟩ := exists_subset_card_eq hcard
  obtain ⟨C₁, C₂, C₃, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
  have hmem : ∀ C ∈ ({C₁, C₂, C₃} : Finset (Finset α)), C ≠ C₀ ∧ C ∈ F.clauses ∧ x ∈ C := by
    intro C hC
    have hm := mem_erase.mp (hSsub (hSeq ▸ hC))
    exact ⟨hm.1, (mem_filter.mp hm.2).1, (mem_filter.mp hm.2).2⟩
  obtain ⟨h10, h1F, hx1⟩ := hmem C₁ (by simp)
  obtain ⟨h20, h2F, hx2⟩ := hmem C₂ (by simp)
  obtain ⟨h30, h3F, hx3⟩ := hmem C₃ (by simp)
  exact ⟨C₁, C₂, C₃, h1F, h2F, h3F, hx1, hx2, hx3, h10, h20, h30, h12, h13, h23⟩

/-- Soundness of `selectActionPhi2o`: on every cleaned `t`-threshold monotone 3-CNF `F` in family
`2o`, `selectActionPhi2o F ((3t - n) % 2 == 0)` satisfies `BranchActionSpec F .twoO t`. -/
theorem selectActionPhi2o_spec [LinearOrder α] {F : MonotoneCNF α} {t : ℕ}
    (hclean : F.IsClean3) (ht : F.IsThreshold t) (hfam : F.InFamily .twoO) :
    BranchActionSpec F .twoO t
      (selectActionPhi2o F ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0)) := by
  obtain ⟨hk, hge2, hclut⟩ := isClean3_iff.mp hclean
  obtain ⟨h2o, hnp⟩ := inFamily_twoO_iff.mp hfam
  unfold selectActionPhi2o
  cases htrip : findTriple F.vars fun a b c ↦
      decide (b < c ∧ a ≠ b ∧ a ≠ c ∧ {a, b} ∈ F.clauses ∧ {a, c} ∈ F.clauses) with
  | none =>
    exfalso
    rw [hasType_twoO_iff] at h2o
    obtain ⟨a, b, c, hab, hac, hbc, habF, hacF⟩ := h2o
    rcases lt_or_gt_of_ne hbc with hlt | hgt
    · have hf := findTriple_eq_none htrip (F.clauses_subset _ habF (by simp : a ∈ _))
        (F.clauses_subset _ habF (by simp : b ∈ _)) (F.clauses_subset _ hacF (by simp : c ∈ _))
      simp [hlt, hab, hac, habF, hacF] at hf
    · have hf := findTriple_eq_none htrip (F.clauses_subset _ habF (by simp : a ∈ _))
        (F.clauses_subset _ hacF (by simp : c ∈ _)) (F.clauses_subset _ habF (by simp : b ∈ _))
      simp [hgt, hac, hab, hacF, habF] at hf
  | some abc =>
    obtain ⟨a, b, c⟩ := abc
    obtain ⟨haV, hbV, hcV, hP⟩ := findTriple_eq_some htrip
    simp only [decide_eq_true_eq] at hP
    obtain ⟨hbc_lt, hab, hac, habF, hacF⟩ := hP
    have hbc : b ≠ c := hbc_lt.ne
    -- Odd `s`
    by_cases heven : (3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 = 0
    swap
    · have hbf : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) = false := by simp [heven]
      simp only [hbf, Bool.not_false, ↓reduceIte, branchActionSpec_branch_iff]
      exact branchSpec_phi2o_odd heven hab hac hbc habF hacF
    have hbt : ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) = true := by simp [heven]
    simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Check for any 2-clause not containing `a` → promote to `.three`.
    cases h3rd : findPair F.vars fun u v ↦
        decide (u < v ∧ u ≠ a ∧ v ≠ a ∧ {u, v} ∈ F.clauses) with
    | some uv =>
      obtain ⟨u, v⟩ := uv
      simp only [Option.isSome_some, ↓reduceIte, branchActionSpec_promote_iff]
      obtain ⟨-, -, h3P⟩ := findPair_eq_some h3rd
      simp only [decide_eq_true_eq] at h3P
      refine ⟨by decide, inFamily_three_iff.mpr ⟨?_, hnp⟩, phiBound_three_le_twoO _ _⟩
      rw [hasType_three_iff]
      have hne_ab_ac : ({a, b} : Finset α) ≠ {a, c} := fun h ↦ by
        have : b ∈ ({a, c} : Finset α) := h ▸ (by simp); simp [hab.symm, hbc] at this
      have hne_ab_uv : ({a, b} : Finset α) ≠ {u, v} := fun h ↦ by
        have : a ∈ ({u, v} : Finset α) := h ▸ by simp
        simp [h3P.2.1.symm, h3P.2.2.1.symm] at this
      have hne_ac_uv : ({a, c} : Finset α) ≠ {u, v} := fun h ↦ by
        have : a ∈ ({u, v} : Finset α) := h ▸ by simp
        simp [h3P.2.1.symm, h3P.2.2.1.symm] at this
      refine ⟨{a, b}, mem_twoClauses.mpr ⟨habF, card_pair hab⟩,
        {a, c}, mem_twoClauses.mpr ⟨hacF, card_pair hac⟩,
        {u, v}, mem_twoClauses.mpr ⟨h3P.2.2.2, card_pair h3P.1.ne⟩,
        hne_ab_ac, hne_ab_uv, hne_ac_uv, ?_⟩
      intro x ⟨hx1, hx2, hx3⟩
      simp only [mem_insert, mem_singleton] at hx1 hx2 hx3
      rcases hx1 with rfl | rfl
      · rcases hx3 with rfl | rfl
        · exact h3P.2.1 rfl
        · exact h3P.2.2.1 rfl
      · rcases hx2 with rfl | rfl
        · exact hab rfl
        · exact hbc rfl
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      -- Every clause not containing `a` has cardinality `3`.
      have hcard3_of_not_a : ∀ C ∈ F.clauses, a ∉ C → C.card = 3 := by
        intro C hCF haC
        have hle := hk.card_le hCF
        have hge := hge2 C hCF
        by_contra hne3
        have hc2 : C.card = 2 := by omega
        obtain ⟨u, v, -, huv, rfl⟩ := twoElems_of_card_two hc2
        have hua : u ≠ a := fun h ↦ haC (h ▸ by simp)
        have hva : v ≠ a := fun h ↦ haC (h ▸ by simp)
        have hf := findPair_eq_none h3rd (F.clauses_subset _ hCF (by simp : u ∈ _))
          (F.clauses_subset _ hCF (by simp : v ∈ _))
        simp [huv, hua, hva, hCF] at hf
      -- P(2o, 1): `3 ≤ F.deg a`
      by_cases hda3 : 3 ≤ F.deg a
      · simp only [hda3, ↓reduceIte, branchActionSpec_branch_iff]
        obtain ⟨C, hCF, haC, hne1, hne2⟩ := exists_third_clause_of_deg_ge3 hda3 {a, b} {a, c}
        have hbC := notMem_of_clutter_pair hclut habF hCF hne1 haC
        have hcC := notMem_of_clutter_pair hclut hacF hCF hne2 haC
        exact branchSpec_phi2o_1 hk heven hab hac hbc habF hacF hCF haC hbC hcC
      simp only [hda3, ↓reduceIte]
      have hda2 : F.deg a ≤ 2 := by omega
      have hne_ab_ac : ({a, b} : Finset α) ≠ {a, c} := fun h ↦ by
        have : b ∈ ({a, c} : Finset α) := h ▸ (by simp); simp [hab.symm, hbc] at this
      have ha_only : ∀ C ∈ F.clauses, a ∈ C → C = {a, b} ∨ C = {a, c} := fun C hC haC ↦
        mem_two_of_deg_two hda2 habF (by simp) hacF (by simp) hne_ab_ac hC haC
      have hnot_a : ∀ C ∈ F.clauses, C ≠ {a, b} → C ≠ {a, c} → a ∉ C := fun C hC h1 h2 haC ↦ by
        rcases ha_only C hC haC with rfl | rfl <;> contradiction
      -- P(2o, 2): `4 ≤ F.deg b` or `4 ≤ F.deg c`
      by_cases hdb4 : 4 ≤ F.deg b
      · simp only [hdb4, ↓reduceIte, branchActionSpec_branch_iff]
        obtain ⟨C₁, C₂, C₃, h1F, h2F, h3F, hb1, hb2, hb3, h10, h20, h30, h12, h13, h23⟩ :=
          exists_three_outside_of_deg_ge4 hdb4 {a, b}
        have ha1 : a ∉ C₁ := hnot_a C₁ h1F h10 fun h ↦ by
          have : b ∈ ({a, c} : Finset α) := h ▸ hb1; simp [hab.symm, hbc] at this
        have ha2 : a ∉ C₂ := hnot_a C₂ h2F h20 fun h ↦ by
          have : b ∈ ({a, c} : Finset α) := h ▸ hb2; simp [hab.symm, hbc] at this
        have ha3 : a ∉ C₃ := hnot_a C₃ h3F h30 fun h ↦ by
          have : b ∈ ({a, c} : Finset α) := h ▸ hb3; simp [hab.symm, hbc] at this
        exact branchSpec_phi2o_2 hnp heven hab hac hbc habF hacF h1F h2F h3F
          (hcard3_of_not_a C₁ h1F ha1) (hcard3_of_not_a C₂ h2F ha2) (hcard3_of_not_a C₃ h3F ha3)
          h12 h13 h23 hb1 hb2 hb3 ha1 ha2 ha3
      simp only [hdb4, ↓reduceIte]
      by_cases hdc4 : 4 ≤ F.deg c
      · simp only [hdc4, ↓reduceIte, branchActionSpec_branch_iff]
        obtain ⟨C₁, C₂, C₃, h1F, h2F, h3F, hc1, hc2, hc3, h10, h20, h30, h12, h13, h23⟩ :=
          exists_three_outside_of_deg_ge4 hdc4 {a, c}
        have ha1 : a ∉ C₁ := hnot_a C₁ h1F (fun h ↦ by
          have : c ∈ ({a, b} : Finset α) := h ▸ hc1; simp [hac.symm, hbc.symm] at this) h10
        have ha2 : a ∉ C₂ := hnot_a C₂ h2F (fun h ↦ by
          have : c ∈ ({a, b} : Finset α) := h ▸ hc2; simp [hac.symm, hbc.symm] at this) h20
        have ha3 : a ∉ C₃ := hnot_a C₃ h3F (fun h ↦ by
          have : c ∈ ({a, b} : Finset α) := h ▸ hc3; simp [hac.symm, hbc.symm] at this) h30
        exact branchSpec_phi2o_2 hnp heven hac hab hbc.symm hacF habF h1F h2F h3F
          (hcard3_of_not_a C₁ h1F ha1) (hcard3_of_not_a C₂ h2F ha2) (hcard3_of_not_a C₃ h3F ha3)
          h12 h13 h23 hc1 hc2 hc3 ha1 ha2 ha3
      simp only [hdc4, ↓reduceIte]
      -- P(2o, 3): `F.deg b = 1` or `F.deg c = 1`
      by_cases hdb1 : F.deg b = 1
      · simp only [hdb1, ↓reduceIte, branchActionSpec_branch_iff]
        exact branchSpec_phi2o_3 ht heven hab hac hbc habF hacF hdb1.le
      simp only [hdb1, ↓reduceIte]
      by_cases hdc1 : F.deg c = 1
      · simp only [hdc1, ↓reduceIte, branchActionSpec_branch_iff]
        exact branchSpec_phi2o_3 ht heven hac hab hbc.symm hacF habF hdc1.le
      simp only [hdc1, ↓reduceIte]
      have hdb_ge1 : 1 ≤ F.deg b := by
        rw [deg_eq]; exact card_pos.mpr ⟨{a, b}, mem_filter.mpr ⟨habF, by simp⟩⟩
      have hdc_ge1 : 1 ≤ F.deg c := by
        rw [deg_eq]; exact card_pos.mpr ⟨{a, c}, mem_filter.mpr ⟨hacF, by simp⟩⟩
      have hdb23 : F.deg b = 2 ∨ F.deg b = 3 := by omega
      have hdc23 : F.deg c = 2 ∨ F.deg c = 3 := by omega
      -- P(2o, 4): `2 ≤ F.codeg b c`
      by_cases hco2 : 2 ≤ F.codeg b c
      · simp only [hco2, ↓reduceIte]
        cases hde : findPair F.vars fun d e ↦
            decide (d < e ∧ d ∉ ({a, b, c} : Finset α) ∧ e ∉ ({a, b, c} : Finset α) ∧
              {b, c, d} ∈ F.clauses ∧ {b, c, e} ∈ F.clauses) with
        | none =>
          exfalso
          rw [codeg_eq] at hco2
          obtain ⟨S, hSsub, hS2⟩ := exists_subset_card_eq hco2
          obtain ⟨C₁, C₂, h12, hSeq⟩ := card_eq_two.mp hS2
          have h1 := mem_filter.mp (hSsub (hSeq ▸ mem_insert_self C₁ {C₂}))
          have h2 := mem_filter.mp (hSsub (hSeq ▸ mem_insert_of_mem (mem_singleton_self C₂)))
          have ha1 : a ∉ C₁ := hnot_a C₁ h1.1
            (fun h ↦ by
              have : c ∈ ({a, b} : Finset α) := h ▸ h1.2.2; simp [hac.symm, hbc.symm] at this)
            (fun h ↦ by have : b ∈ ({a, c} : Finset α) := h ▸ h1.2.1; simp [hab.symm, hbc] at this)
          have ha2 : a ∉ C₂ := hnot_a C₂ h2.1
            (fun h ↦ by
              have : c ∈ ({a, b} : Finset α) := h ▸ h2.2.2; simp [hac.symm, hbc.symm] at this)
            (fun h ↦ by have : b ∈ ({a, c} : Finset α) := h ▸ h2.2.1; simp [hab.symm, hbc] at this)
          obtain ⟨d, hdb', hdc', hC₁eq⟩ :=
            card_three_insert_other (hcard3_of_not_a C₁ h1.1 ha1) hbc h1.2.1 h1.2.2
          obtain ⟨e, heb', hec', hC₂eq⟩ :=
            card_three_insert_other (hcard3_of_not_a C₂ h2.1 ha2) hbc h2.2.1 h2.2.2
          have hde_ne : d ≠ e := fun h ↦ h12 (by rw [hC₁eq, hC₂eq, h])
          have hda' : d ≠ a := fun h ↦ ha1 (hC₁eq ▸ h ▸ by simp)
          have hea' : e ≠ a := fun h ↦ ha2 (hC₂eq ▸ h ▸ by simp)
          have hdF : {b, c, d} ∈ F.clauses := hC₁eq ▸ h1.1
          have heF : {b, c, e} ∈ F.clauses := hC₂eq ▸ h2.1
          rcases lt_or_gt_of_ne hde_ne with hlt | hgt
          · have hf := findPair_eq_none hde (F.clauses_subset _ hdF (by simp : d ∈ _))
              (F.clauses_subset _ heF (by simp : e ∈ _))
            simp [hlt, hda', hdb', hdc', hea', heb', hec', hdF, heF] at hf
          · have hf := findPair_eq_none hde (F.clauses_subset _ heF (by simp : e ∈ _))
              (F.clauses_subset _ hdF (by simp : d ∈ _))
            simp [hgt, hda', hdb', hdc', hea', heb', hec', hdF, heF] at hf
        | some de =>
          obtain ⟨d, e⟩ := de
          obtain ⟨-, -, hdeP⟩ := findPair_eq_some hde
          simp only [decide_eq_true_eq, mem_insert, mem_singleton, not_or, ← ne_eq] at hdeP
          obtain ⟨hde_lt, ⟨hda', hdb', hdc'⟩, ⟨hea', heb', hec'⟩, hdF, heF⟩ := hdeP
          have hdist5 : ([a, b, c, d, e] : List α).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
            exact ⟨⟨hab, hac, hda'.symm, hea'.symm⟩, ⟨hbc, hdb'.symm, heb'.symm⟩,
              ⟨hdc'.symm, hec'.symm⟩, hde_lt.ne⟩
          rw [branchActionSpec_branch_iff]
          exact branchSpec_phi2o_4 ht heven hdist5 habF hacF hda2 hdF heF
      simp only [hco2, ↓reduceIte]
      -- Case `F.codeg b c = 1`
      by_cases hco1 : F.codeg b c = 1
      · simp only [hco1, ↓reduceIte]
        cases hd_find : findFinset F.vars fun d ↦
            decide (d ∉ ({a, b, c} : Finset α) ∧ {b, c, d} ∈ F.clauses) with
        | none =>
          exfalso
          have hpos : 0 < (F.clauses.filter fun C ↦ b ∈ C ∧ c ∈ C).card := by
            rw [← codeg_eq]; omega
          obtain ⟨C, hC⟩ := card_pos.mp hpos
          rw [mem_filter] at hC
          have haC : a ∉ C := hnot_a C hC.1
            (fun h ↦ by
              have : c ∈ ({a, b} : Finset α) := h ▸ hC.2.2; simp [hac.symm, hbc.symm] at this)
            (fun h ↦ by have : b ∈ ({a, c} : Finset α) := h ▸ hC.2.1; simp [hab.symm, hbc] at this)
          obtain ⟨d, hdb', hdc', rfl⟩ :=
            card_three_insert_other (hcard3_of_not_a C hC.1 haC) hbc hC.2.1 hC.2.2
          have hda' : d ≠ a := fun h ↦ haC (h ▸ by simp)
          have hf := findFinset_eq_none hd_find (F.clauses_subset _ hC.1 (by simp : d ∈ _))
          simp [hda', hdb', hdc', hC.1] at hf
        | some d =>
          obtain ⟨hdV, hdP⟩ := findFinset_eq_some hd_find
          simp only [decide_eq_true_eq, mem_insert, mem_singleton, not_or, ← ne_eq] at hdP
          obtain ⟨⟨hda', hdb', hdc'⟩, hbcd⟩ := hdP
          have hdist4 : ([a, b, c, d] : List α).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
            exact ⟨⟨hab, hac, hda'.symm⟩, ⟨hbc, hdb'.symm⟩, hdc'.symm⟩
          have hdist4_sw : ([a, c, b, d] : List α).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
            exact ⟨⟨hac, hab, hda'.symm⟩, ⟨hbc.symm, hdc'.symm⟩, hdb'.symm⟩
          have hbcd_sw : {c, b, d} ∈ F.clauses := by
            convert hbcd using 1; ext x; simp [or_left_comm]
          have hco_uniq : ∀ C ∈ F.clauses, b ∈ C → c ∈ C → C = {b, c, d} := by
            intro C hCF hbC hcC
            by_contra hne
            have hsub : ({({b, c, d} : Finset α), C} : Finset (Finset α)) ⊆
                F.clauses.filter fun D ↦ b ∈ D ∧ c ∈ D := by
              intro D hD; simp only [mem_insert, mem_singleton] at hD
              rcases hD with rfl | rfl
              · exact mem_filter.mpr ⟨hbcd, by simp, by simp⟩
              · exact mem_filter.mpr ⟨hCF, hbC, hcC⟩
            have h2 := card_le_card hsub
            rw [card_pair (Ne.symm hne), ← codeg_eq] at h2; omega
          -- Helper for `d ∈ Cb` case (`branchSpec_phi2o_5b`)
          have h5b_of : ∀ (x y : α) (hx : a ≠ x) (hy : a ≠ y) (hxy : x ≠ y)
              (hdx : d ≠ x) (hdy : d ≠ y)
              (haxF : {a, x} ∈ F.clauses) (hayF : {a, y} ∈ F.clauses)
              (hxyd : {x, y, d} ∈ F.clauses) (Cx : Finset α),
              Cx ∈ F.clauses → x ∈ Cx → d ∈ Cx → a ∉ Cx → y ∉ Cx → Cx.card = 3 →
              BranchSpec F .twoO t
                [⟨{a, x}, {y}, .zero⟩, ⟨{x, y}, {a}, .zero⟩, ⟨{a}, {x}, .twoO⟩] := by
            intro x y hx hy hxy hdx hdy haxF hayF hxyd Cx hCxF hxCx hdCx haCx hyCx hCx3
            obtain ⟨f, hfx, hfd, rfl⟩ := card_three_insert_other hCx3 hdx.symm hxCx hdCx
            have hfa : f ≠ a := fun h ↦ haCx (h ▸ by simp)
            have hfy : f ≠ y := fun h ↦ hyCx (h ▸ by simp)
            have hd5 : ([a, x, y, d, f] : List α).Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
              exact ⟨⟨hx, hy, hda'.symm, hfa.symm⟩, ⟨hxy, hdx.symm, hfx.symm⟩,
                ⟨hdy.symm, hfy.symm⟩, hfd.symm⟩
            exact branchSpec_phi2o_5b ht hnp heven hd5 haxF hayF hda2 hxyd hCxF
          by_cases hbc3 : F.deg b = 3 ∧ F.deg c = 3
          · simp only [hbc3, and_self, ↓reduceIte]
            cases hCb : findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b} ∧ C ≠ {b, c, d}) with
            | none =>
              exfalso
              obtain ⟨C, hCF, hbC, h1, h2⟩ :=
                exists_third_clause_of_deg_ge3 hbc3.1.ge {a, b} {b, c, d}
              have hf := findClause_eq_none hk hCb hCF; simp [hbC, h1, h2] at hf
            | some Cb =>
              dsimp only
              obtain ⟨hCbF, hCbP⟩ := findClause_eq_some hCb
              simp only [decide_eq_true_eq] at hCbP
              obtain ⟨hbCb, hCb_ne1, hCb_ne2⟩ := hCbP
              have haCb : a ∉ Cb := hnot_a Cb hCbF hCb_ne1 fun h ↦ by
                have : b ∈ ({a, c} : Finset α) := h ▸ hbCb; simp [hab.symm, hbc] at this
              have hcCb : c ∉ Cb := fun hc' ↦ hCb_ne2 (hco_uniq Cb hCbF hbCb hc')
              have hCb3 : Cb.card = 3 := hcard3_of_not_a Cb hCbF haCb
              split_ifs with hdCb
              · rw [branchActionSpec_branch_iff]
                exact h5b_of b c hab hac hbc hdb' hdc' habF hacF hbcd Cb hCbF hbCb hdCb
                  haCb hcCb hCb3
              · obtain ⟨Cc, hCcF, hcCc, hCc_ne1, hCc_ne2⟩ :=
                  exists_third_clause_of_deg_ge3 hbc3.2.ge {a, c} {b, c, d}
                have haCc : a ∉ Cc := hnot_a Cc hCcF (fun h ↦ by
                  have : c ∈ ({a, b} : Finset α) := h ▸ hcCc
                  simp [hac.symm, hbc.symm] at this) hCc_ne1
                have hbCc : b ∉ Cc := fun hb' ↦ hCc_ne2 (hco_uniq Cc hCcF hb' hcCc)
                rw [branchActionSpec_branch_iff]
                exact branchSpec_phi2o_5a ht heven hdist4 habF hacF hda2 hbcd hCbF hCcF hCb3
                  (hcard3_of_not_a Cc hCcF haCc) hbCb haCb hcCb hdCb hcCc haCc hbCc
          · simp only [hbc3, ↓reduceIte]
            by_cases hdb3 : F.deg b = 3
            · simp only [hdb3, ↓reduceIte]
              have hdc2 : F.deg c ≤ 2 := by omega
              cases hCb : findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b} ∧ C ≠ {b, c, d}) with
              | none =>
                exfalso
                obtain ⟨C, hCF, hbC, h1, h2⟩ :=
                  exists_third_clause_of_deg_ge3 hdb3.ge {a, b} {b, c, d}
                have hf := findClause_eq_none hk hCb hCF; simp [hbC, h1, h2] at hf
              | some Cb =>
                dsimp only
                obtain ⟨hCbF, hCbP⟩ := findClause_eq_some hCb
                simp only [decide_eq_true_eq] at hCbP
                obtain ⟨hbCb, hCb_ne1, hCb_ne2⟩ := hCbP
                have haCb : a ∉ Cb := hnot_a Cb hCbF hCb_ne1 fun h ↦ by
                  have : b ∈ ({a, c} : Finset α) := h ▸ hbCb; simp [hab.symm, hbc] at this
                have hcCb : c ∉ Cb := fun hc' ↦ hCb_ne2 (hco_uniq Cb hCbF hbCb hc')
                have hCb3 : Cb.card = 3 := hcard3_of_not_a Cb hCbF haCb
                split_ifs with hdCb
                · rw [branchActionSpec_branch_iff]
                  exact h5b_of b c hab hac hbc hdb' hdc' habF hacF hbcd Cb hCbF hbCb hdCb
                    haCb hcCb hCb3
                · rw [branchActionSpec_branch_iff]
                  exact branchSpec_phi2o_5c1 ht heven hdist4 habF hacF hda2 hdc2 hbcd hCbF hCb3
                    hbCb haCb hcCb hdCb
            · simp only [hdb3, ↓reduceIte]
              by_cases hdc3 : F.deg c = 3
              · simp only [hdc3, ↓reduceIte]
                have hdb2 : F.deg b ≤ 2 := by omega
                cases hCc : findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {a, c} ∧ C ≠ {b, c, d}) with
                | none =>
                  exfalso
                  obtain ⟨C, hCF, hcC, h1, h2⟩ :=
                    exists_third_clause_of_deg_ge3 hdc3.ge {a, c} {b, c, d}
                  have hf := findClause_eq_none hk hCc hCF; simp [hcC, h1, h2] at hf
                | some Cc =>
                  dsimp only
                  obtain ⟨hCcF, hCcP⟩ := findClause_eq_some hCc
                  simp only [decide_eq_true_eq] at hCcP
                  obtain ⟨hcCc, hCc_ne1, hCc_ne2⟩ := hCcP
                  have haCc : a ∉ Cc := hnot_a Cc hCcF (fun h ↦ by
                    have : c ∈ ({a, b} : Finset α) := h ▸ hcCc; simp [hac.symm, hbc.symm] at this)
                    hCc_ne1
                  have hbCc : b ∉ Cc := fun hb' ↦ hCc_ne2 (hco_uniq Cc hCcF hb' hcCc)
                  have hCc3 : Cc.card = 3 := hcard3_of_not_a Cc hCcF haCc
                  split_ifs with hdCc
                  · rw [branchActionSpec_branch_iff]
                    exact h5b_of c b hac hab hbc.symm hdc' hdb' hacF habF hbcd_sw Cc hCcF hcCc hdCc
                      haCc hbCc hCc3
                  · rw [branchActionSpec_branch_iff]
                    exact branchSpec_phi2o_5c1 ht heven hdist4_sw hacF habF hda2 hdb2 hbcd_sw hCcF
                      hCc3 hcCc haCc hbCc hdCc
              · -- `deg b = 2 ∧ deg c = 2` (`P(2o, 9)`)
                simp only [hdc3, ↓reduceIte]
                have hdb2 : F.deg b ≤ 2 := by omega
                have hdc2 : F.deg c ≤ 2 := by omega
                by_cases hdd1 : F.deg d = 1
                · simp only [hdd1, ↓reduceIte, branchActionSpec_branch_iff]
                  exact branchSpec_phi2o_9a ht heven hdist4 habF hacF hbcd hda2 hdb2 hdc2 hdd1.le
                · simp only [hdd1, ↓reduceIte, branchActionSpec_branch_iff]
                  have hdd_ge1 : 1 ≤ F.deg d := by
                    rw [deg_eq]; exact card_pos.mpr ⟨{b, c, d}, mem_filter.mpr ⟨hbcd, by simp⟩⟩
                  have hgt : 1 < (F.clauses.filter fun C ↦ d ∈ C).card := by rw [← deg_eq]; omega
                  obtain ⟨Cd, hCd, hCd_ne⟩ := Finset.exists_mem_ne hgt {b, c, d}
                  have hCdF := (mem_filter.mp hCd).1
                  have hdCd := (mem_filter.mp hCd).2
                  have hne_ab_bcd : ({a, b} : Finset α) ≠ {b, c, d} := fun h ↦ by
                    have : a ∈ ({b, c, d} : Finset α) := h ▸ by simp
                    simp [hab, hac, hda'.symm] at this
                  have hne_ac_bcd : ({a, c} : Finset α) ≠ {b, c, d} := fun h ↦ by
                    have : a ∈ ({b, c, d} : Finset α) := h ▸ by simp
                    simp [hab, hac, hda'.symm] at this
                  have haCd : a ∉ Cd := hnot_a Cd hCdF
                    (fun h ↦ by
                      have : d ∈ ({a, b} : Finset α) := h ▸ hdCd; simp [hda', hdb'] at this)
                    (fun h ↦ by
                      have : d ∈ ({a, c} : Finset α) := h ▸ hdCd; simp [hda', hdc'] at this)
                  have hbCd : b ∉ Cd := fun hb' ↦ by
                    rcases mem_two_of_deg_two hdb2 habF (by simp) hbcd (by simp)
                      hne_ab_bcd hCdF hb' with
                      rfl | rfl
                    · exact haCd (by simp)
                    · exact hCd_ne rfl
                  have hcCd : c ∉ Cd := fun hc' ↦ by
                    rcases mem_two_of_deg_two hdc2 hacF (by simp) hbcd (by simp)
                      hne_ac_bcd hCdF hc' with
                      rfl | rfl
                    · exact haCd (by simp)
                    · exact hCd_ne rfl
                  exact branchSpec_phi2o_9b ht heven hdist4 habF hacF hbcd hda2 hdb2 hdc2 hCdF
                    (hcard3_of_not_a Cd hCdF haCd) hdCd haCd hbCd hcCd
      · -- Case `F.codeg b c = 0`
        have hco0 : F.codeg b c = 0 := by omega
        have hno_bc : ∀ C ∈ F.clauses, b ∈ C → c ∉ C := fun C hCF hbC hcC ↦ by
          have : 0 < (F.clauses.filter fun D ↦ b ∈ D ∧ c ∈ D).card :=
            card_pos.mpr ⟨C, mem_filter.mpr ⟨hCF, hbC, hcC⟩⟩
          rw [← codeg_eq] at this; omega
        simp only [hco1, ↓reduceIte]
        by_cases hdb3 : F.deg b = 3
        · simp only [hdb3, ↓reduceIte]
          cases hCb1 : findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b}) with
          | none =>
            exfalso
            have hgt : 1 < (F.clauses.filter fun C ↦ b ∈ C).card := by rw [← deg_eq]; omega
            obtain ⟨C, hC, hne⟩ := Finset.exists_mem_ne hgt {a, b}
            have hf := findClause_eq_none hk hCb1 (mem_filter.mp hC).1
            simp [(mem_filter.mp hC).2, hne] at hf
          | some Cb₁ =>
            dsimp only
            obtain ⟨hCb₁F, hCb₁P⟩ := findClause_eq_some hCb1
            simp only [decide_eq_true_eq] at hCb₁P
            cases hCb2 : findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b} ∧ C ≠ Cb₁) with
            | none =>
              exfalso
              obtain ⟨C, hCF, hbC, h1, h2⟩ := exists_third_clause_of_deg_ge3 hdb3.ge {a, b} Cb₁
              have hf := findClause_eq_none hk hCb2 hCF; simp [hbC, h1, h2] at hf
            | some Cb₂ =>
              dsimp only
              obtain ⟨hCb₂F, hCb₂P⟩ := findClause_eq_some hCb2
              simp only [decide_eq_true_eq] at hCb₂P
              have hgtc : 1 < (F.clauses.filter fun C ↦ c ∈ C).card := by rw [← deg_eq]; omega
              obtain ⟨Cc, hCc, hCc_ne⟩ := Finset.exists_mem_ne hgtc {a, c}
              have hCcF := (mem_filter.mp hCc).1
              have hcCc := (mem_filter.mp hCc).2
              have ha1 : a ∉ Cb₁ := hnot_a Cb₁ hCb₁F hCb₁P.2 fun h ↦ by
                have : b ∈ ({a, c} : Finset α) := h ▸ hCb₁P.1; simp [hab.symm, hbc] at this
              have ha2 : a ∉ Cb₂ := hnot_a Cb₂ hCb₂F hCb₂P.2.1 fun h ↦ by
                have : b ∈ ({a, c} : Finset α) := h ▸ hCb₂P.1; simp [hab.symm, hbc] at this
              have haCc : a ∉ Cc := hnot_a Cc hCcF (fun h ↦ by
                have : c ∈ ({a, b} : Finset α) := h ▸ hcCc
                simp [hac.symm, hbc.symm] at this) hCc_ne
              have hbCc : b ∉ Cc := fun hb' ↦ hno_bc Cc hCcF hb' hcCc
              rw [branchActionSpec_branch_iff]
              exact branchSpec_phi2o_6 ht hnp heven hab hac hbc habF hacF hda2 hCb₁F hCb₂F hCcF
                (hcard3_of_not_a Cb₁ hCb₁F ha1) (hcard3_of_not_a Cb₂ hCb₂F ha2)
                (hcard3_of_not_a Cc hCcF haCc) hCb₂P.2.2.symm hCb₁P.1 hCb₂P.1 ha1 ha2 hcCc haCc hbCc
        · simp only [hdb3, ↓reduceIte]
          by_cases hdc3 : F.deg c = 3
          · simp only [hdc3, ↓reduceIte]
            cases hCc1 : findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {a, c}) with
            | none =>
              exfalso
              have hgt : 1 < (F.clauses.filter fun C ↦ c ∈ C).card := by rw [← deg_eq]; omega
              obtain ⟨C, hC, hne⟩ := Finset.exists_mem_ne hgt {a, c}
              have hf := findClause_eq_none hk hCc1 (mem_filter.mp hC).1
              simp [(mem_filter.mp hC).2, hne] at hf
            | some Cc₁ =>
              dsimp only
              obtain ⟨hCc₁F, hCc₁P⟩ := findClause_eq_some hCc1
              simp only [decide_eq_true_eq] at hCc₁P
              cases hCc2 : findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {a, c} ∧ C ≠ Cc₁) with
              | none =>
                exfalso
                obtain ⟨C, hCF, hcC, h1, h2⟩ := exists_third_clause_of_deg_ge3 hdc3.ge {a, c} Cc₁
                have hf := findClause_eq_none hk hCc2 hCF; simp [hcC, h1, h2] at hf
              | some Cc₂ =>
                dsimp only
                obtain ⟨hCc₂F, hCc₂P⟩ := findClause_eq_some hCc2
                simp only [decide_eq_true_eq] at hCc₂P
                have hgtb : 1 < (F.clauses.filter fun C ↦ b ∈ C).card := by rw [← deg_eq]; omega
                obtain ⟨Cb, hCb, hCb_ne⟩ := Finset.exists_mem_ne hgtb {a, b}
                have hCbF := (mem_filter.mp hCb).1
                have hbCb := (mem_filter.mp hCb).2
                have ha1 : a ∉ Cc₁ := hnot_a Cc₁ hCc₁F (fun h ↦ by
                  have : c ∈ ({a, b} : Finset α) := h ▸ hCc₁P.1; simp [hac.symm, hbc.symm] at this)
                  hCc₁P.2
                have ha2 : a ∉ Cc₂ := hnot_a Cc₂ hCc₂F (fun h ↦ by
                  have : c ∈ ({a, b} : Finset α) := h ▸ hCc₂P.1; simp [hac.symm, hbc.symm] at this)
                  hCc₂P.2.1
                have haCb : a ∉ Cb := hnot_a Cb hCbF hCb_ne fun h ↦ by
                  have : b ∈ ({a, c} : Finset α) := h ▸ hbCb; simp [hab.symm, hbc] at this
                have hcCb : c ∉ Cb := hno_bc Cb hCbF hbCb
                rw [branchActionSpec_branch_iff]
                exact branchSpec_phi2o_6 ht hnp heven hac hab hbc.symm hacF habF hda2
                  hCc₁F hCc₂F hCbF
                  (hcard3_of_not_a Cc₁ hCc₁F ha1) (hcard3_of_not_a Cc₂ hCc₂F ha2)
                  (hcard3_of_not_a Cb hCbF haCb) hCc₂P.2.2.symm hCc₁P.1 hCc₂P.1 ha1 ha2
                  hbCb haCb hcCb
          · -- `deg b = 2 ∧ deg c = 2` (`P(2o, 10)`)
            simp only [hdc3, ↓reduceIte]
            have hdb2 : F.deg b ≤ 2 := by omega
            cases hCb : findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b}) with
            | none =>
              exfalso
              have hgt : 1 < (F.clauses.filter fun C ↦ b ∈ C).card := by rw [← deg_eq]; omega
              obtain ⟨C, hC, hne⟩ := Finset.exists_mem_ne hgt {a, b}
              have hf := findClause_eq_none hk hCb (mem_filter.mp hC).1
              simp [(mem_filter.mp hC).2, hne] at hf
            | some Cb =>
              dsimp only
              obtain ⟨hCbF, hCbP⟩ := findClause_eq_some hCb
              simp only [decide_eq_true_eq] at hCbP
              have haCb : a ∉ Cb := hnot_a Cb hCbF hCbP.2 fun h ↦ by
                have : b ∈ ({a, c} : Finset α) := h ▸ hCbP.1; simp [hab.symm, hbc] at this
              have hcCb : c ∉ Cb := hno_bc Cb hCbF hCbP.1
              have hCb3 : Cb.card = 3 := hcard3_of_not_a Cb hCbF haCb
              obtain ⟨d, e, hde_eq, hde_lt, hCb_er⟩ :=
                twoElems_of_card_two (by rw [card_erase_of_mem hCbP.1, hCb3])
              have hCb_set : Cb = {b, d, e} := by rw [← insert_erase hCbP.1, hCb_er]
              have hd_nb : d ≠ b := (mem_erase.mp (hCb_er ▸ mem_insert_self d {e})).1
              have he_nb : e ≠ b :=
                (mem_erase.mp (hCb_er ▸ mem_insert_of_mem (mem_singleton_self e))).1
              have hd_na : d ≠ a := fun h ↦ haCb (hCb_set ▸ h ▸ by simp)
              have he_na : e ≠ a := fun h ↦ haCb (hCb_set ▸ h ▸ by simp)
              have hd_nc : d ≠ c := fun h ↦ hcCb (hCb_set ▸ h ▸ by simp)
              have he_nc : e ≠ c := fun h ↦ hcCb (hCb_set ▸ h ▸ by simp)
              have hgtc : 1 < (F.clauses.filter fun C ↦ c ∈ C).card := by rw [← deg_eq]; omega
              obtain ⟨Cc, hCc, hCc_ne⟩ := Finset.exists_mem_ne hgtc {a, c}
              have hCcF := (mem_filter.mp hCc).1
              have hcCc := (mem_filter.mp hCc).2
              have haCc : a ∉ Cc := hnot_a Cc hCcF (fun h ↦ by
                have : c ∈ ({a, b} : Finset α) := h ▸ hcCc
                simp [hac.symm, hbc.symm] at this) hCc_ne
              have hbCc : b ∉ Cc := fun hb' ↦ hno_bc Cc hCcF hb' hcCc
              have hd5 : ([a, b, c, d, e] : List α).Nodup := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, not_false_eq_true, and_true, ← ne_eq]
                exact ⟨⟨hab, hac, hd_na.symm, he_na.symm⟩, ⟨hbc, hd_nb.symm, he_nb.symm⟩,
                  ⟨hd_nc.symm, he_nc.symm⟩, hde_lt.ne⟩
              simp only [hde_eq, branchActionSpec_branch_iff]
              exact branchSpec_phi2o_10 ht heven hd5 habF hacF hda2 hdb2 (hCb_set ▸ hCbF) hCcF
                (hcard3_of_not_a Cc hCcF haCc) hcCc haCc hbCc

end Papers.arxiv_2601_04072
