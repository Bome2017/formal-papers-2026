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
# Case Lemmas for Formula Type `0` (`Φ_0`)

This module formalizes the structural lemmas and complete branching selectors for Type `0`
(`UpperBounds/phi0.tex`, cases `P(0, 1)` through `P(0, 6)`) and Type `1`
(`UpperBounds/oneclause/phi1.tex`, cases `P(1, 1)` and `P(1, 2)`).

## Main definitions

- `selectActionPhi0`: computable branching/promotion selector for cleaned monotone 3-CNFs in
  family `0`.
- `selectActionPhi1`: computable branching selector for cleaned monotone 3-CNFs in family `1`.

## Main results

- `lemma_Egraph` (`lemma:Egraph`, `UpperBounds/phi0.tex:21-24`): outside `P(0, 2)`, `P(0, 3)`, and
  `P(0, 4)`, external clauses incident to distinct vertices of a 3-clause are pairwise disjoint.
- `phi0_covering_lemma` (`UpperBounds/phi0.tex:26-28`): every nonempty 3-uniform monotone CNF
  satisfies at least one of `P(0, 1)` through `P(0, 6)`.
- `selectActionPhi0_spec`, `selectActionPhi1_spec`: full `BranchActionSpec` soundness certificates
  for Types `0` and `1`.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF

variable {α : Type*}

/-! ### Private Structural Helpers -/

private theorem card_filter_le_of_deg_le [DecidableEq α] {F : MonotoneCNF α} {x : α} {k : ℕ}
    (h : F.deg x ≤ k) : (F.clauses.filter fun C ↦ x ∈ C).card ≤ k := by
  rwa [← deg_eq]

/-- If `F.deg x ≤ 1`, any clause containing `x` equals the unique clause `C₀` containing `x`. -/
theorem eq_of_mem_deg_one [DecidableEq α] {F : MonotoneCNF α} {x : α} {C₀ C : Finset α}
    (hdeg : F.deg x ≤ 1) (hC₀ : C₀ ∈ F.clauses) (hx₀ : x ∈ C₀)
    (hC : C ∈ F.clauses) (hx : x ∈ C) : C = C₀ := by
  by_contra hne
  have hsub : ({C₀, C} : Finset (Finset α)) ⊆ F.clauses.filter fun D ↦ x ∈ D := by
    intro D hD
    simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact mem_filter.mpr ⟨hC₀, hx₀⟩
    · exact mem_filter.mpr ⟨hC, hx⟩
  have h2 := card_le_card hsub
  rw [card_pair (Ne.symm hne), ← deg_eq] at h2
  omega

private theorem mem_two_clauses_of_deg_two [DecidableEq α] {F : MonotoneCNF α} {x : α}
    {C₁ C₂ C : Finset α} (hdeg : F.deg x ≤ 2)
    (hC₁ : C₁ ∈ F.clauses) (hx₁ : x ∈ C₁)
    (hC₂ : C₂ ∈ F.clauses) (hx₂ : x ∈ C₂) (hne : C₁ ≠ C₂)
    (hC : C ∈ F.clauses) (hx : x ∈ C) : C = C₁ ∨ C = C₂ := by
  by_contra hnot
  push Not at hnot
  have hsub : ({C₁, C₂, C} : Finset (Finset α)) ⊆ F.clauses.filter fun D ↦ x ∈ D := by
    intro D hD
    simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hC₁, hx₁⟩
    · exact mem_filter.mpr ⟨hC₂, hx₂⟩
    · exact mem_filter.mpr ⟨hC, hx⟩
  have h3 := card_le_card hsub
  rw [card_insert_of_notMem, card_pair hnot.2.symm, ← deg_eq] at h3
  · omega
  · simp [hne, hnot.1.symm]

private theorem eq_of_mem_codeg_one [DecidableEq α] {F : MonotoneCNF α} {x y : α}
    {C₁ C₂ : Finset α} (hco : F.codeg x y ≤ 1)
    (hC₁ : C₁ ∈ F.clauses) (hx₁ : x ∈ C₁) (hy₁ : y ∈ C₁)
    (hC₂ : C₂ ∈ F.clauses) (hx₂ : x ∈ C₂) (hy₂ : y ∈ C₂) : C₁ = C₂ := by
  by_contra hne
  have hsub : ({C₁, C₂} : Finset (Finset α)) ⊆ F.clauses.filter fun D ↦ x ∈ D ∧ y ∈ D := by
    intro D hD
    simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact mem_filter.mpr ⟨hC₁, hx₁, hy₁⟩
    · exact mem_filter.mpr ⟨hC₂, hx₂, hy₂⟩
  have h2 := card_le_card hsub
  rw [card_pair hne, ← codeg_eq] at h2
  omega

private theorem mem_of_mem_codeg_ge_deg [DecidableEq α] {F : MonotoneCNF α} {a b : α}
    (hdeg : F.deg a ≤ 2) (hco : 2 ≤ F.codeg a b) {C : Finset α}
    (hC : C ∈ F.clauses) (ha : a ∈ C) : b ∈ C := by
  have hsub : F.clauses.filter (fun D ↦ a ∈ D ∧ b ∈ D) ⊆ F.clauses.filter (fun D ↦ a ∈ D) := by
    intro D hD
    rw [mem_filter] at hD ⊢
    exact ⟨hD.1, hD.2.1⟩
  have heq : F.clauses.filter (fun D ↦ a ∈ D ∧ b ∈ D) = F.clauses.filter (fun D ↦ a ∈ D) :=
    eq_of_subset_of_card_le hsub (by rw [← deg_eq, ← codeg_eq]; omega)
  have hmem : C ∈ F.clauses.filter (fun D ↦ a ∈ D ∧ b ∈ D) := by
    rw [heq]; exact mem_filter.mpr ⟨hC, ha⟩
  exact (mem_filter.mp hmem).2.2

/-- A 3-element set containing distinct `a, b` equals `{a, b, x}` for a unique `x ∉ {a, b}`. -/
theorem card_three_insert_other [DecidableEq α] {C : Finset α} {a b : α}
    (h3 : C.card = 3) (hab : a ≠ b) (ha : a ∈ C) (hb : b ∈ C) :
    ∃ x : α, x ≠ a ∧ x ≠ b ∧ C = {a, b, x} := by
  have hcard : ((C.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, h3]
  obtain ⟨x, hx⟩ := card_eq_one.mp hcard
  have hxmem : x ∈ (C.erase a).erase b := hx ▸ mem_singleton_self x
  have hxb : x ≠ b := (mem_erase.mp hxmem).1
  have hxa : x ≠ a := (mem_erase.mp (mem_erase.mp hxmem).2).1
  have hxC : x ∈ C := (mem_erase.mp (mem_erase.mp hxmem).2).2
  refine ⟨x, hxa, hxb, ?_⟩
  ext z
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hz
    by_cases hza : z = a
    · exact Or.inl hza
    · by_cases hzb : z = b
      · exact Or.inr (Or.inl hzb)
      · have : z ∈ (C.erase a).erase b := mem_erase.mpr ⟨hzb, mem_erase.mpr ⟨hza, hz⟩⟩
        rw [hx, mem_singleton] at this
        exact Or.inr (Or.inr this)
  · rintro (rfl | rfl | rfl) <;> assumption

private theorem card_three_other_two [DecidableEq α] {C : Finset α} {a : α}
    (h3 : C.card = 3) (ha : a ∈ C) :
    ∃ b c : α, b ≠ c ∧ b ≠ a ∧ c ≠ a ∧ C = {a, b, c} := by
  have hcard : (C.erase a).card = 2 := by rw [card_erase_of_mem ha, h3]
  obtain ⟨b, c, hbc, hEq⟩ := card_eq_two.mp hcard
  have hbmem : b ∈ C.erase a := hEq ▸ mem_insert_self b {c}
  have hcmem : c ∈ C.erase a := hEq ▸ mem_insert_of_mem (mem_singleton_self c)
  refine ⟨b, c, hbc, (mem_erase.mp hbmem).1, (mem_erase.mp hcmem).1, ?_⟩
  rw [← insert_erase ha, hEq]

private theorem pair_sdiff_eq [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Finset α) \ {a} = {b, c} := by
  ext z
  simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hne⟩
    · exact (hne rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
    · exact ⟨Or.inr (Or.inr rfl), hac.symm⟩

private theorem pair_sdiff_eq_of_notMem [DecidableEq α] {a b c : α} {neg : Finset α}
    (ha : a ∈ neg) (hb : b ∉ neg) (hc : c ∉ neg) :
    ({a, b, c} : Finset α) \ neg = {b, c} := by
  ext z
  simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hne⟩
    · exact (hne ha).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), hb⟩
    · exact ⟨Or.inr (Or.inr rfl), hc⟩

/-! ### `lemma:Egraph` and Covering Lemma (`UpperBounds/phi0.tex:21-28`) -/

/-- **Lemma `lemma:Egraph` (`UpperBounds/phi0.tex:21-24`)**:
If a 3-uniform monotone CNF `F` has maximum degree `≤ 2`, maximum pair-codegree `≤ 1`, and no
triangle configuration, then for every clause `C ∈ F.clauses` and distinct `x, y ∈ C`, any two
clauses `S_x ≠ C` (containing `x`) and `S_y ≠ C` (containing `y`) are disjoint. -/
theorem lemma_Egraph [DecidableEq α] {F : MonotoneCNF α}
    (huni : F.IsUniform 3) (_hdeg : ∀ v : α, F.deg v ≤ 2)
    (hco : ∀ u v : α, u ≠ v → F.codeg u v ≤ 1) (htri : ¬ F.ContainsTriangle)
    {C Sx Sy : Finset α} (hC : C ∈ F.clauses) (hSx : Sx ∈ F.clauses) (hSy : Sy ∈ F.clauses)
    {x y : α} (hxy : x ≠ y) (hxC : x ∈ C) (hyC : y ∈ C)
    (hxS : x ∈ Sx) (hyS : y ∈ Sy) (hSxC : Sx ≠ C) (hSyC : Sy ≠ C) :
    Disjoint Sx Sy := by
  rw [Finset.disjoint_left]
  intro z hzSx hzSy
  have hzx : z ≠ x := by
    rintro rfl
    exact hSyC (eq_of_mem_codeg_one (hco z y hxy) hSy hzSy hyS hC hxC hyC)
  have hzy : z ≠ y := by
    rintro rfl
    exact hSxC (eq_of_mem_codeg_one (hco x z hxy) hSx hxS hzSx hC hxC hyC)
  obtain ⟨w, hwx, hwy, rfl⟩ := card_three_insert_other (huni.card_eq hC) hxy hxC hyC
  have hzw : z ≠ w := by
    rintro rfl
    exact hSxC (eq_of_mem_codeg_one (hco x z hwx.symm) hSx hxS hzSx hC
      (by simp) (by simp))
  have hSx_eq : ∃ d : α, d ≠ x ∧ d ≠ z ∧ Sx = {x, z, d} :=
    card_three_insert_other (huni.card_eq hSx) hzx.symm hxS hzSx
  have hSy_eq : ∃ e : α, e ≠ y ∧ e ≠ z ∧ Sy = {y, z, e} :=
    card_three_insert_other (huni.card_eq hSy) hzy.symm hyS hzSy
  obtain ⟨d, hdx, hdz, rfl⟩ := hSx_eq
  obtain ⟨e, hey, hez, rfl⟩ := hSy_eq
  have hdy : d ≠ y := by
    rintro rfl
    exact hSxC (eq_of_mem_codeg_one (hco x d hxy) hSx (by simp) (by simp) hC (by simp) (by simp))
  have hex : e ≠ x := by
    rintro rfl
    exact hSyC (eq_of_mem_codeg_one (hco e y hxy) hSy (by simp) (by simp) hC (by simp) (by simp))
  -- Wait: `{x, y, w}`, `{y, z, e}`, `{x, z, d}` form a triangle on core `{x, y, z}`!
  apply htri
  rw [containsTriangle_iff]
  refine ⟨x, y, z, w, e, d, hxy, hzx.symm, hzy.symm, ?_, ?_, ?_, hC, hSy, hSx⟩
  · simp [hwx, hwy, hzw.symm]
  · simp [hex, hey, hez]
  · simp [hdx, hdy, hdz]

/-- **Covering Lemma (`UpperBounds/phi0.tex:26-28`)**:
Every nonempty 3-uniform monotone CNF `F` satisfies at least one of the six Type-`0` structural
properties: (1) some pair has codegree `≥ 3`, (2) some vertex has degree `≥ 3`, (3) some pair has
codegree `≥ 2`, (4) `F.ContainsTriangle`, (5) `F.ContainsRefE`, or (6) some variable appears in
exactly one clause of `F`. -/
theorem phi0_covering_lemma [DecidableEq α] {F : MonotoneCNF α}
    (huni : F.IsUniform 3) (hne : F.clauses.Nonempty) :
    (∃ a b : α, a ≠ b ∧ 3 ≤ F.codeg a b) ∨
    (∃ a : α, 3 ≤ F.deg a) ∨
    (∃ a b : α, a ≠ b ∧ 2 ≤ F.codeg a b) ∨
    F.ContainsTriangle ∨
    F.ContainsRefE ∨
    (∃ a : α, F.deg a = 1) := by
  by_cases h1 : ∃ a b : α, a ≠ b ∧ 3 ≤ F.codeg a b
  · exact Or.inl h1
  by_cases h2 : ∃ a : α, 3 ≤ F.deg a
  · exact Or.inr (Or.inl h2)
  by_cases h3 : ∃ a b : α, a ≠ b ∧ 2 ≤ F.codeg a b
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : F.ContainsTriangle
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  by_cases h6 : ∃ a : α, F.deg a = 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  -- Otherwise every vertex in any clause `C = {a, b, c}` has degree exactly `2`, yielding `RefE`.
  push Not at h2 h3 h6
  have hdeg2 : ∀ v : α, F.deg v ≤ 2 := fun v ↦ Nat.lt_succ_iff.mp (h2 v)
  have hco1 : ∀ u v : α, u ≠ v → F.codeg u v ≤ 1 := fun u v huv ↦ Nat.lt_succ_iff.mp (h3 u v huv)
  obtain ⟨C, hC⟩ := hne
  have hC3 : C.card = 3 := huni.card_eq hC
  obtain ⟨a, haC⟩ := card_pos.mp (by omega : 0 < C.card)
  obtain ⟨b, c, hbc, hba, hca, rfl⟩ := card_three_other_two hC3 haC
  have hother : ∀ v ∈ ({a, b, c} : Finset α), ∃ S ∈ F.clauses, v ∈ S ∧ S ≠ {a, b, c} := by
    intro v hv
    have hv1 : 1 ≤ F.deg v := by
      rw [deg_eq]; exact card_pos.mpr ⟨{a, b, c}, mem_filter.mpr ⟨hC, hv⟩⟩
    have hv2 : F.deg v = 2 := by
      have hne1 := h6 v
      have hle2 := hdeg2 v
      omega
    have hgt : 1 < (F.clauses.filter fun D ↦ v ∈ D).card := by rw [← deg_eq]; omega
    obtain ⟨S, hS, hS'⟩ := Finset.exists_mem_ne hgt {a, b, c}
    exact ⟨S, (mem_filter.mp hS).1, (mem_filter.mp hS).2, hS'⟩
  obtain ⟨Sa, hSa, haSa, hSa_ne⟩ := hother a (by simp)
  obtain ⟨Sb, hSb, hbSb, hSb_ne⟩ := hother b (by simp)
  obtain ⟨Sc, hSc, hcSc, hSc_ne⟩ := hother c (by simp)
  obtain ⟨d, e, hde, hda, hea, rfl⟩ := card_three_other_two (huni.card_eq hSa) haSa
  obtain ⟨f, g, hfg, hfb, hgb, rfl⟩ := card_three_other_two (huni.card_eq hSb) hbSb
  obtain ⟨h, i, hhi, hhc, hic, rfl⟩ := card_three_other_two (huni.card_eq hSc) hcSc
  have hdisj_ab := lemma_Egraph huni hdeg2 hco1 h4 hC hSa hSb hba.symm (by simp) (by simp)
    (by simp) (by simp) hSa_ne hSb_ne
  have hdisj_ac := lemma_Egraph huni hdeg2 hco1 h4 hC hSa hSc hca.symm (by simp) (by simp)
    (by simp) (by simp) hSa_ne hSc_ne
  have hdisj_bc := lemma_Egraph huni hdeg2 hco1 h4 hC hSb hSc hbc (by simp) (by simp)
    (by simp) (by simp) hSb_ne hSc_ne
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
  rw [containsRefE_iff]
  refine ⟨a, b, c, d, e, f, g, h, i, hba.symm, hca.symm, hbc, hde, hfg, hhi, ?_, hC, hSa, hSb, hSc⟩
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [mem_insert, mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hx2 with h' | h' | h'
    · exact hda h'
    · exact Finset.disjoint_left.mp hdisj_ab (by simp : x ∈ _) (by simp [h'])
    · exact Finset.disjoint_left.mp hdisj_ac (by simp : x ∈ _) (by simp [h'])
  · rcases hx2 with h' | h' | h'
    · exact hea h'
    · exact Finset.disjoint_left.mp hdisj_ab (by simp : x ∈ _) (by simp [h'])
    · exact Finset.disjoint_left.mp hdisj_ac (by simp : x ∈ _) (by simp [h'])
  · rcases hx2 with h' | h' | h'
    · exact Finset.disjoint_left.mp hdisj_ab (by simp [h']) (by simp : x ∈ _)
    · exact hfb h'
    · exact Finset.disjoint_left.mp hdisj_bc (by simp : x ∈ _) (by simp [h'])
  · rcases hx2 with h' | h' | h'
    · exact Finset.disjoint_left.mp hdisj_ab (by simp [h']) (by simp : x ∈ _)
    · exact hgb h'
    · exact Finset.disjoint_left.mp hdisj_bc (by simp : x ∈ _) (by simp [h'])
  · rcases hx2 with h' | h' | h'
    · exact Finset.disjoint_left.mp hdisj_ac (by simp [h']) (by simp : x ∈ _)
    · exact Finset.disjoint_left.mp hdisj_bc (by simp [h']) (by simp : x ∈ _)
    · exact hhc h'
  · rcases hx2 with h' | h' | h'
    · exact Finset.disjoint_left.mp hdisj_ac (by simp [h']) (by simp : x ∈ _)
    · exact Finset.disjoint_left.mp hdisj_bc (by simp [h']) (by simp : x ∈ _)
    · exact hic h'

/-! ### Private Branch-Spec Builders for Each Type `0` Case -/

/-- Case `P(0, 1a)`: `a` always appears with `b`, and `{a, b, c}, {a, b, d}, {a, b, e}` are three
distinct 3-clauses. -/
theorem branchSpec_phi0_1a [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {a b c d e : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hc1 : {a, b, c} ∈ F.clauses) (hc2 : {a, b, d} ∈ F.clauses) (hc3 : {a, b, e} ∈ F.clauses)
    (halways : ∀ C ∈ F.clauses, a ∈ C → b ∈ C) :
    BranchSpec F .zero t
      [⟨{a}, {b}, .zero⟩, ⟨{b}, {a}, .zero⟩, ⟨{c, d, e}, {a, b}, .zero⟩] := by
  have haV : a ∈ F.vars := F.clauses_subset _ hc1 (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ hc1 (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ hc1 (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ hc2 (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ hc3 (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · exact validBranch_zero (by simp [haV]) (by simp [hbV])
        (disjoint_singleton.mpr hab) (by simp)
    · exact validBranch_zero (by simp [hbV]) (by simp [haV])
        (disjoint_singleton.mpr hab.symm) (by simp)
    · refine validBranch_zero ?_ ?_ ?_ (one_le_card_add_of_mem_left (x := c) (by simp))
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · have hbγ : b ∉ γ := fun hbγ ↦ notMem_of_forall_mem_exists_other ht hγ
        (fun C hC haC ↦ ⟨b, halways C hC haC, hab.symm, hbγ⟩) haγ
      exact ⟨⟨{a}, {b}, .zero⟩, by simp, singleton_subset_iff.mpr haγ,
        disjoint_singleton_left.mpr hbγ⟩
    · by_cases hbγ : b ∈ γ
      · exact ⟨⟨{b}, {a}, .zero⟩, by simp, singleton_subset_iff.mpr hbγ,
          disjoint_singleton_left.mpr haγ⟩
      · have hhit : ∀ z : α, {a, b, z} ∈ F.clauses → z ∈ γ := by
          intro z hz
          obtain ⟨w, hwγ, hwC⟩ := hTr.hits hz
          simp only [mem_insert, mem_singleton] at hwC
          rcases hwC with rfl | rfl | rfl
          · exact (haγ hwγ).elim
          · exact (hbγ hwγ).elim
          · exact hwγ
        have hcγ := hhit c hc1
        have hdγ := hhit d hc2
        have heγ := hhit e hc3
        refine ⟨⟨{c, d, e}, {a, b}, .zero⟩, by simp, ?_, ?_⟩
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact haγ hz2
          · exact hbγ hz2
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := b) (by simp) (by simp)⟩
  · have h3 : ({c, d, e} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hde]; simp [hcd, hce]
    have h2 : ({a, b} : Finset α).card = 2 := card_pair hab
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h3, h2] <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(0, 1b)`: `a` appears in some clause `Ca` not containing `b`, alongside three
3-clauses `{a, b, c}, {a, b, d}, {a, b, e}`. -/
theorem branchSpec_phi0_1b [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hk : F.IsKCNF 3) {a b c d e : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hc1 : {a, b, c} ∈ F.clauses) (hc2 : {a, b, d} ∈ F.clauses) (hc3 : {a, b, e} ∈ F.clauses)
    {Ca : Finset α} (hCa : Ca ∈ F.clauses) (haCa : a ∈ Ca) (hbCa : b ∉ Ca) :
    BranchSpec F .zero t
      [⟨{a}, ∅, .zero⟩, ⟨{b}, {a}, .one⟩, ⟨{c, d, e}, {a, b}, .zero⟩] := by
  have haV : a ∈ F.vars := F.clauses_subset _ hc1 (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ hc1 (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ hc1 (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ hc2 (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ hc3 (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · exact validBranch_zero (by simp [haV]) (empty_subset _) (disjoint_empty_right _) (by simp)
    · refine validBranch_one_of_clause (by simp [hbV]) (by simp [haV])
        (disjoint_singleton.mpr hab.symm) (by simp) hCa (disjoint_singleton_right.mpr hbCa) ?_
      rw [sdiff_singleton_eq_erase, card_erase_of_mem haCa]
      have := hk.card_le hCa
      omega
    · refine validBranch_zero ?_ ?_ ?_ (one_le_card_add_of_mem_left (x := c) (by simp))
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .zero⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · by_cases hbγ : b ∈ γ
      · exact ⟨⟨{b}, {a}, .one⟩, by simp, singleton_subset_iff.mpr hbγ,
          disjoint_singleton_left.mpr haγ⟩
      · have hhit : ∀ z : α, {a, b, z} ∈ F.clauses → z ∈ γ := by
          intro z hz
          obtain ⟨w, hwγ, hwC⟩ := hTr.hits hz
          simp only [mem_insert, mem_singleton] at hwC
          rcases hwC with rfl | rfl | rfl
          · exact (haγ hwγ).elim
          · exact (hbγ hwγ).elim
          · exact hwγ
        have hcγ := hhit c hc1
        have hdγ := hhit d hc2
        have heγ := hhit e hc3
        refine ⟨⟨{c, d, e}, {a, b}, .zero⟩, by simp, ?_, ?_⟩
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact haγ hz2
          · exact hbγ hz2
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := b) (by simp) (by simp)⟩
  · have h3 : ({c, d, e} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hde]; simp [hcd, hce]
    have h2 : ({a, b} : Finset α).card = 2 := card_pair hab
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h3, h2] <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(0, 2)`: `F.NoPairInThree`, `F.IsUniform 3`, and `3 ≤ F.deg a`. -/
theorem branchSpec_phi0_2 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (huni : F.IsUniform 3) (hnp : F.NoPairInThree) {a : α} (haV : a ∈ F.vars)
    (hdeg : 3 ≤ F.deg a) :
    BranchSpec F .zero t [⟨{a}, ∅, .zero⟩, ⟨∅, {a}, .three⟩] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_zero (by simp [haV]) (empty_subset _) (disjoint_empty_right _) (by simp)
    · rw [deg_eq] at hdeg
      obtain ⟨S, hSsub, hS3⟩ := exists_subset_card_eq hdeg
      obtain ⟨C₁, C₂, C₃, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
      have hmem : ∀ C ∈ ({C₁, C₂, C₃} : Finset (Finset α)), C ∈ F.clauses ∧ a ∈ C := fun C hC ↦
        mem_filter.mp (hSsub (hSeq ▸ hC))
      obtain ⟨hC₁, ha₁⟩ := hmem C₁ (by simp)
      obtain ⟨hC₂, ha₂⟩ := hmem C₂ (by simp)
      obtain ⟨hC₃, ha₃⟩ := hmem C₃ (by simp)
      have h2cl : ∀ C ∈ F.clauses, a ∈ C → C \ {a} ∈ (F.restrict ∅ {a}).twoClauses := by
        intro C hC haC
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨C, hC, disjoint_empty_right C, rfl⟩, ?_⟩
        rw [sdiff_singleton_eq_erase, card_erase_of_mem haC, huni.card_eq hC]
      have hinj : ∀ A B : Finset α, a ∈ A → a ∈ B → A \ {a} = B \ {a} → A = B := by
        intro A B haA haB heq
        rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase] at heq
        rw [← insert_erase haA, ← insert_erase haB, heq]
      refine validBranch_three_of_clauses (empty_subset _) (by simp [haV])
        (disjoint_empty_left _) (by simp) hnp
        (h2cl C₁ hC₁ ha₁) (h2cl C₂ hC₂ ha₂) (h2cl C₃ hC₃ ha₃)
        (fun h ↦ h12 (hinj C₁ C₂ ha₁ ha₂ h))
        (fun h ↦ h13 (hinj C₁ C₃ ha₁ ha₃ h))
        (fun h ↦ h23 (hinj C₂ C₃ ha₂ ha₃ h)) ?_
      intro w ⟨hw1, hw2, hw3⟩
      rw [mem_sdiff, mem_singleton] at hw1 hw2 hw3
      have hsub : ({C₁, C₂, C₃} : Finset (Finset α)) ⊆ F.clauses.filter fun D ↦ a ∈ D ∧ w ∈ D := by
        intro D hD
        simp only [mem_insert, mem_singleton] at hD
        rcases hD with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hC₁, ha₁, hw1.1⟩
        · exact mem_filter.mpr ⟨hC₂, ha₂, hw2.1⟩
        · exact mem_filter.mpr ⟨hC₃, ha₃, hw3.1⟩
      have hle := card_le_card hsub
      rw [card_insert_of_notMem, card_pair h23] at hle
      · have hnp' := (noPairInThree_iff.mp hnp) a w (Ne.symm hw1.2)
        omega
      · simp [h12, h13]
  · intro γ hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .zero⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · exact ⟨⟨∅, {a}, .three⟩, by simp, empty_subset _, disjoint_singleton_left.mpr haγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(0, 3)`: `F.IsUniform 3`, `∀ v, F.deg v ≤ 2`, `F.NoPairInThree`,
`2 ≤ F.codeg a b`. -/
theorem branchSpec_phi0_3 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (huni : F.IsUniform 3) (hnp : F.NoPairInThree)
    (hdeg : ∀ v : α, F.deg v ≤ 2) {a b : α} (hab : a ≠ b) (hco : 2 ≤ F.codeg a b) :
    BranchSpec F .zero t [⟨{a}, {b}, .zero⟩, ⟨∅, {a}, .twoO⟩] := by
  rw [codeg_eq] at hco
  obtain ⟨S, hSsub, hS2⟩ := exists_subset_card_eq hco
  obtain ⟨C₁, C₂, h12, hSeq⟩ := card_eq_two.mp hS2
  have h1 := mem_filter.mp (hSsub (hSeq ▸ mem_insert_self C₁ {C₂}))
  have h2 := mem_filter.mp (hSsub (hSeq ▸ mem_insert_of_mem (mem_singleton_self C₂)))
  obtain ⟨c, hca, hcb, rfl⟩ := card_three_insert_other (huni.card_eq h1.1) hab h1.2.1 h1.2.2
  obtain ⟨d, hda, hdb, rfl⟩ := card_three_insert_other (huni.card_eq h2.1) hab h2.2.1 h2.2.2
  have hcd : c ≠ d := fun h ↦ h12 (by rw [h])
  have haV : a ∈ F.vars := F.clauses_subset _ h1.1 (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ h1.1 (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact validBranch_zero (by simp [haV]) (by simp [hbV])
        (disjoint_singleton.mpr hab) (by simp)
    · exact validBranch_twoO_of_clauses (empty_subset _) (by simp [haV])
        (disjoint_empty_left _) (by simp) hnp hcb.symm hdb.symm hcd
        h1.1 (disjoint_empty_right _) (pair_sdiff_eq hab hca.symm)
        h2.1 (disjoint_empty_right _) (pair_sdiff_eq hab hda.symm)
  · intro γ hγ
    by_cases haγ : a ∈ γ
    · have hbγ : b ∉ γ := fun hbγ ↦ notMem_of_forall_mem_exists_other ht hγ
        (fun C hC haC ↦ ⟨b, mem_of_mem_codeg_ge_deg (hdeg a) (by rwa [codeg_eq]) hC haC,
          hab.symm, hbγ⟩) haγ
      exact ⟨⟨{a}, {b}, .zero⟩, by simp, singleton_subset_iff.mpr haγ,
        disjoint_singleton_left.mpr hbγ⟩
    · exact ⟨⟨∅, {a}, .twoO⟩, by simp, empty_subset _, disjoint_singleton_left.mpr haγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(0, 4)` (Triangle): `{a, b, d}, {b, c, e}, {a, c, f}` under max degree `≤ 2` and max
codegree `≤ 1`. All six variables `a, b, c, d, e, f` are pairwise distinct, yielding the exact
7-branch decomposition with ratio sums `103 / 108` (even) and `1` (odd). -/
theorem branchSpec_phi0_4 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (hdeg : ∀ v : α, F.deg v ≤ 2)
    (hco : ∀ u v : α, u ≠ v → F.codeg u v ≤ 1)
    {a b c d e f : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hd : d ∉ ({a, b, c} : Finset α)) (he : e ∉ ({a, b, c} : Finset α))
    (hf : f ∉ ({a, b, c} : Finset α))
    (h1 : {a, b, d} ∈ F.clauses) (h2 : {b, c, e} ∈ F.clauses) (h3 : {a, c, f} ∈ F.clauses) :
    BranchSpec F .zero t
      [ ⟨{a, e}, {b, c}, .zero⟩
      , ⟨{b, f}, {a, c}, .zero⟩
      , ⟨{c, d}, {a, b}, .zero⟩
      , ⟨{a, b}, {c, e, f}, .zero⟩
      , ⟨{b, c}, {a, d, f}, .zero⟩
      , ⟨{a, c}, {b, d, e}, .zero⟩
      , ⟨{d, e, f}, {a, b, c}, .zero⟩ ] := by
  simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hd he hf
  obtain ⟨hda, hdb, hdc⟩ := hd
  obtain ⟨hea, heb, hec⟩ := he
  obtain ⟨hfa, hfb, hfc⟩ := hf
  have hc12 : ({a, b, d} : Finset α) ≠ {b, c, e} := fun h ↦ by
    have : c ∈ ({a, b, d} : Finset α) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h' | h'
    · exact hac h'.symm
    · exact hbc h'.symm
    · exact hdc h'.symm
  have hc13 : ({a, b, d} : Finset α) ≠ {a, c, f} := fun h ↦ by
    have : c ∈ ({a, b, d} : Finset α) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h' | h'
    · exact hac h'.symm
    · exact hbc h'.symm
    · exact hdc h'.symm
  have hc23 : ({b, c, e} : Finset α) ≠ {a, c, f} := fun h ↦ by
    have : a ∈ ({b, c, e} : Finset α) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h' | h'
    · exact hab h'
    · exact hac h'
    · exact hea h'.symm
  have hde : d ≠ e := by
    intro h; subst h
    exact hc12 (eq_of_mem_codeg_one (hco b d hdb.symm) h1 (by simp) (by simp)
      h2 (by simp) (by simp))
  have hdf : d ≠ f := by
    intro h; subst h
    exact hc13 (eq_of_mem_codeg_one (hco a d hda.symm) h1 (by simp) (by simp)
      h3 (by simp) (by simp))
  have hef : e ≠ f := by
    intro h; subst h
    exact hc23 (eq_of_mem_codeg_one (hco c e hec.symm) h2 (by simp) (by simp)
      h3 (by simp) (by simp))
  have haV : a ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ h2 (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ h2 (by simp)
  have hfV : f ∈ F.vars := F.clauses_subset _ h3 (by simp)
  have ha_only : ∀ C ∈ F.clauses, a ∈ C → C = {a, b, d} ∨ C = {a, c, f} := fun C hC haC ↦
    mem_two_clauses_of_deg_two (hdeg a) h1 (by simp) h3 (by simp) hc13 hC haC
  have hb_only : ∀ C ∈ F.clauses, b ∈ C → C = {a, b, d} ∨ C = {b, c, e} := fun C hC hbC ↦
    mem_two_clauses_of_deg_two (hdeg b) h1 (by simp) h2 (by simp) hc12 hC hbC
  have hc_only : ∀ C ∈ F.clauses, c ∈ C → C = {b, c, e} ∨ C = {a, c, f} := fun C hC hcC ↦
    mem_two_clauses_of_deg_two (hdeg c) h2 (by simp) h3 (by simp) hc23 hC hcC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine validBranch_zero ?_ ?_ ?_ (one_le_card_add_of_mem_left (mem_insert_self _ _)) <;>
      first
      | (intro x hx; simp only [mem_insert, mem_singleton] at hx;
          rcases hx with rfl | rfl | rfl <;> assumption)
      | (rw [Finset.disjoint_left]; intro x hx1 hx2;
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl | rfl <;>
            contradiction)
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ <;> by_cases hbγ : b ∈ γ <;> by_cases hcγ : c ∈ γ
    · -- `(1, 1, 1)` impossible: `γ.erase a` hits `{a, b, d}` via `b` and `{a, c, f}` via `c`.
      exfalso
      exact notMem_of_forall_mem_exists_other ht hγ (fun C hC haC ↦ by
        rcases ha_only C hC haC with rfl | rfl
        · exact ⟨b, by simp, hab.symm, hbγ⟩
        · exact ⟨c, by simp, hac.symm, hcγ⟩) haγ
    · -- `(1, 1, 0)` forces `e = f = 0`.
      have hfγ : f ∉ γ := notMem_of_unique_critical_clause ht hγ haγ
        (fun C hC haC hne ↦ by
          rcases ha_only C hC haC with rfl | rfl
          · exact ⟨b, by simp, hab.symm, hbγ⟩
          · exact (hne rfl).elim)
        (by simp) hfa
      have heγ : e ∉ γ := notMem_of_unique_critical_clause ht hγ hbγ
        (fun C hC hbC hne ↦ by
          rcases hb_only C hC hbC with rfl | rfl
          · exact ⟨a, by simp, hab, haγ⟩
          · exact (hne rfl).elim)
        (by simp) heb
      refine ⟨⟨{a, b}, {c, e, f}, .zero⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl <;> contradiction
    · -- `(1, 0, 1)` forces `d = e = 0`.
      have hdγ : d ∉ γ := notMem_of_unique_critical_clause ht hγ haγ
        (fun C hC haC hne ↦ by
          rcases ha_only C hC haC with rfl | rfl
          · exact (hne rfl).elim
          · exact ⟨c, by simp, hac.symm, hcγ⟩)
        (by simp) hda
      have heγ : e ∉ γ := notMem_of_unique_critical_clause ht hγ hcγ
        (fun C hC hcC hne ↦ by
          rcases hc_only C hC hcC with rfl | rfl
          · exact (hne rfl).elim
          · exact ⟨a, by simp, hac, haγ⟩)
        (by simp) hec
      refine ⟨⟨{a, c}, {b, d, e}, .zero⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl <;> contradiction
    · -- `(1, 0, 0)` forces `e = 1`.
      have heγ : e ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits h2
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl | rfl
        · exact (hbγ hxγ).elim
        · exact (hcγ hxγ).elim
        · exact hxγ
      refine ⟨⟨{a, e}, {b, c}, .zero⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl <;> contradiction
    · -- `(0, 1, 1)` forces `d = f = 0`.
      have hdγ : d ∉ γ := notMem_of_unique_critical_clause ht hγ hbγ
        (fun C hC hbC hne ↦ by
          rcases hb_only C hC hbC with rfl | rfl
          · exact (hne rfl).elim
          · exact ⟨c, by simp, hbc.symm, hcγ⟩)
        (by simp) hdb
      have hfγ : f ∉ γ := notMem_of_unique_critical_clause ht hγ hcγ
        (fun C hC hcC hne ↦ by
          rcases hc_only C hC hcC with rfl | rfl
          · exact ⟨b, by simp, hbc, hbγ⟩
          · exact (hne rfl).elim)
        (by simp) hfc
      refine ⟨⟨{b, c}, {a, d, f}, .zero⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl <;> contradiction
    · -- `(0, 1, 0)` forces `f = 1`.
      have hfγ : f ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits h3
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl | rfl
        · exact (haγ hxγ).elim
        · exact (hcγ hxγ).elim
        · exact hxγ
      refine ⟨⟨{b, f}, {a, c}, .zero⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl <;> contradiction
    · -- `(0, 0, 1)` forces `d = 1`.
      have hdγ : d ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits h1
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl | rfl
        · exact (haγ hxγ).elim
        · exact (hbγ hxγ).elim
        · exact hxγ
      refine ⟨⟨{c, d}, {a, b}, .zero⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl <;> contradiction
    · -- `(0, 0, 0)` forces `d = e = f = 1`.
      have hdγ : d ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits h1
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl | rfl
        · exact (haγ hxγ).elim
        · exact (hbγ hxγ).elim
        · exact hxγ
      have heγ : e ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits h2
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl | rfl
        · exact (hbγ hxγ).elim
        · exact (hcγ hxγ).elim
        · exact hxγ
      have hfγ : f ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits h3
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl | rfl
        · exact (haγ hxγ).elim
        · exact (hcγ hxγ).elim
        · exact hxγ
      refine ⟨⟨{d, e, f}, {a, b, c}, .zero⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl <;> contradiction
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_right (x := b) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_right (x := c) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := b) (by simp) (by simp),
        Branch.exclusive_right (x := a) (by simp) (by simp),
        Branch.exclusive_right (x := c) (by simp) (by simp),
        Branch.exclusive_left (x := b) (by simp) (by simp),
        Branch.exclusive_left (x := b) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := c) (by simp) (by simp),
        Branch.exclusive_right (x := b) (by simp) (by simp),
        Branch.exclusive_right (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := c) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := b) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := b) (by simp) (by simp),
        Branch.exclusive_left (x := b) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := a) (by simp) (by simp)⟩
  · have h_ae : ({a, e} : Finset α).card = 2 := card_pair hea.symm
    have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_bf : ({b, f} : Finset α).card = 2 := card_pair hfb.symm
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_cd : ({c, d} : Finset α).card = 2 := card_pair hdc.symm
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_cef : ({c, e, f} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hef]; simp [hec.symm, hfc.symm]
    have h_adf : ({a, d, f} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hdf]; simp [hda.symm, hfa.symm]
    have h_bde : ({b, d, e} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hde]; simp [hdb.symm, heb.symm]
    have h_def : ({d, e, f} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hef]; simp [hde, hdf]
    have h_abc : ({a, b, c} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hbc]; simp [hab, hac]
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h_ae, h_bc, h_bf, h_ac, h_cd, h_ab, h_cef, h_adf, h_bde, h_def,
        h_abc] <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(0, 5)` (`RefE`): spine `{a, b, c}` and pairwise disjoint arms `{a, d, e}`, `{b, f, g}`,
`{c, h, i}` (all 9 vertices distinct, `deg a = deg b = deg c = 2`). -/
theorem branchSpec_phi0_5 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (hnp : F.NoPairInThree) (hdeg : ∀ v : α, F.deg v ≤ 2)
    {a b c d e f g h i : α}
    (hdist : ([a, b, c, d, e, f, g, h, i] : List α).Nodup)
    (h0 : {a, b, c} ∈ F.clauses) (h1 : {a, d, e} ∈ F.clauses)
    (h2 : {b, f, g} ∈ F.clauses) (h3 : {c, h, i} ∈ F.clauses) :
    BranchSpec F .zero t
      [ ⟨{a}, {b, c}, .twoD⟩
      , ⟨{b}, {a, c}, .twoD⟩
      , ⟨{c}, {a, b}, .twoD⟩
      , ⟨{b, c}, {a, f, g, h, i}, .one⟩
      , ⟨{a, c}, {b, d, e, h, i}, .one⟩
      , ⟨{a, b}, {c, d, e, f, g}, .one⟩
      , ⟨{a, b, c}, {d, e, f, g, h, i}, .zero⟩ ] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had, hae, haf, hag, hah, hai⟩,
    ⟨hbc, hbd, hbe, hbf, hbg, hbh, hbi⟩,
    ⟨hcd, hce, hcf, hcg, hch, hci⟩,
    ⟨hde, hdf, hdg, hdh, hdi⟩,
    ⟨hef, heg, heh, hei⟩,
    ⟨hfg, hfh, hfi⟩,
    ⟨hgh, hgi⟩, hhi⟩ := hdist
  have haV : a ∈ F.vars := F.clauses_subset _ h0 (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ h0 (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ h0 (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have hfV : f ∈ F.vars := F.clauses_subset _ h2 (by simp)
  have hgV : g ∈ F.vars := F.clauses_subset _ h2 (by simp)
  have hhV : h ∈ F.vars := F.clauses_subset _ h3 (by simp)
  have hiV : i ∈ F.vars := F.clauses_subset _ h3 (by simp)
  have hne01 : ({a, b, c} : Finset α) ≠ {a, d, e} := fun h' ↦ by
    have : b ∈ ({a, d, e} : Finset α) := h' ▸ by simp
    simp [hab.symm, hbd, hbe] at this
  have hne02 : ({a, b, c} : Finset α) ≠ {b, f, g} := fun h' ↦ by
    have : a ∈ ({b, f, g} : Finset α) := h' ▸ by simp
    simp [hab, haf, hag] at this
  have hne03 : ({a, b, c} : Finset α) ≠ {c, h, i} := fun h' ↦ by
    have : a ∈ ({c, h, i} : Finset α) := h' ▸ by simp
    simp [hac, hah, hai] at this
  have ha_only : ∀ C ∈ F.clauses, a ∈ C → C = {a, b, c} ∨ C = {a, d, e} := fun C hC haC ↦
    mem_two_clauses_of_deg_two (hdeg a) h0 (by simp) h1 (by simp) hne01 hC haC
  have hb_only : ∀ C ∈ F.clauses, b ∈ C → C = {a, b, c} ∨ C = {b, f, g} := fun C hC hbC ↦
    mem_two_clauses_of_deg_two (hdeg b) h0 (by simp) h2 (by simp) hne02 hC hbC
  have hc_only : ∀ C ∈ F.clauses, c ∈ C → C = {a, b, c} ∨ C = {c, h, i} := fun C hC hcC ↦
    mem_two_clauses_of_deg_two (hdeg c) h0 (by simp) h3 (by simp) hne03 hC hcC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact validBranch_twoD_of_clauses (by simp [haV])
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by simp [hab, hac]) (by simp) hnp hfg hhi hfh hfi hgh hgi
        h2 (by simp [hab, haf, hag])
        (pair_sdiff_eq_of_notMem (by simp) (by simp [hbf.symm, hcf.symm])
          (by simp [hbg.symm, hcg.symm]))
        h3 (by simp [hac, hah, hai])
        (pair_sdiff_eq_of_notMem (by simp) (by simp [hbh.symm, hch.symm])
          (by simp [hbi.symm, hci.symm]))
    · exact validBranch_twoD_of_clauses (by simp [hbV])
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by simp [hab.symm, hbc]) (by simp) hnp hde hhi hdh hdi heh hei
        h1 (by simp [hab.symm, hbd, hbe])
        (pair_sdiff_eq_of_notMem (by simp) (by simp [had.symm, hcd.symm])
          (by simp [hae.symm, hce.symm]))
        h3 (by simp [hbc, hbh, hbi])
        (pair_sdiff_eq_of_notMem (by simp) (by simp [hah.symm, hch.symm])
          (by simp [hai.symm, hci.symm]))
    · exact validBranch_twoD_of_clauses (by simp [hcV])
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by simp [hac.symm, hbc.symm]) (by simp) hnp hde hfg hdf hdg hef heg
        h1 (by simp [hac.symm, hcd, hce])
        (pair_sdiff_eq_of_notMem (by simp) (by simp [had.symm, hbd.symm])
          (by simp [hae.symm, hbe.symm]))
        h2 (by simp [hbc.symm, hcf, hcg])
        (pair_sdiff_eq_of_notMem (by simp) (by simp [haf.symm, hbf.symm])
          (by simp [hag.symm, hbg.symm]))
    · refine validBranch_one_of_clause
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl | rfl | rfl | rfl <;>
            contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) h1
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl <;>
            contradiction) ?_
      have heq : ({a, d, e} : Finset α) \ {a, f, g, h, i} = {d, e} :=
        pair_sdiff_eq_of_notMem (by simp) (by simp [had.symm, hdf, hdg, hdh, hdi])
          (by simp [hae.symm, hef, heg, heh, hei])
      rw [heq, card_pair hde]
    · refine validBranch_one_of_clause
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl | rfl | rfl | rfl <;>
            contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) h2
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl <;>
            contradiction) ?_
      have heq : ({b, f, g} : Finset α) \ {b, d, e, h, i} = {f, g} :=
        pair_sdiff_eq_of_notMem (by simp) (by simp [hbf.symm, hdf.symm, hef.symm, hfh, hfi])
          (by simp [hbg.symm, hdg.symm, heg.symm, hgh, hgi])
      rw [heq, card_pair hfg]
    · refine validBranch_one_of_clause
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl | rfl | rfl | rfl <;>
            contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) h3
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl <;>
            contradiction) ?_
      have heq : ({c, h, i} : Finset α) \ {c, d, e, f, g} = {h, i} :=
        pair_sdiff_eq_of_notMem (by simp)
          (by simp [hch.symm, hdh.symm, heh.symm, hfh.symm, hgh.symm])
          (by simp [hci.symm, hdi.symm, hei.symm, hfi.symm, hgi.symm])
      rw [heq, card_pair hhi]
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
            contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    have hkill_a : ∀ (w : α), w ∈ ({b, c} : Finset α) → w ∈ γ → a ∈ γ → d ∉ γ ∧ e ∉ γ := by
      intro w hw hwγ haγ
      have hwa : w ≠ a := by
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hab.symm
        · exact hac.symm
      have hcrit : ∀ C ∈ F.clauses, a ∈ C → C ≠ {a, d, e} → ∃ z ∈ C, z ≠ a ∧ z ∈ γ :=
        fun C hC haC hne ↦ by
          rcases ha_only C hC haC with rfl | rfl
          · exact ⟨w, by simp [hw], hwa, hwγ⟩
          · exact (hne rfl).elim
      exact ⟨notMem_of_unique_critical_clause ht hγ haγ hcrit (by simp) had.symm,
        notMem_of_unique_critical_clause ht hγ haγ hcrit (by simp) hae.symm⟩
    have hkill_b : ∀ (w : α), w ∈ ({a, c} : Finset α) → w ∈ γ → b ∈ γ → f ∉ γ ∧ g ∉ γ := by
      intro w hw hwγ hbγ
      have hwb : w ≠ b := by
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hab
        · exact hbc.symm
      have hcrit : ∀ C ∈ F.clauses, b ∈ C → C ≠ {b, f, g} → ∃ z ∈ C, z ≠ b ∧ z ∈ γ :=
        fun C hC hbC hne ↦ by
          rcases hb_only C hC hbC with rfl | rfl
          · exact ⟨w, (by
              simp only [mem_insert, mem_singleton] at hw ⊢
              rcases hw with rfl | rfl <;> simp), hwb, hwγ⟩
          · exact (hne rfl).elim
      exact ⟨notMem_of_unique_critical_clause ht hγ hbγ hcrit (by simp) hbf.symm,
        notMem_of_unique_critical_clause ht hγ hbγ hcrit (by simp) hbg.symm⟩
    have hkill_c : ∀ (w : α), w ∈ ({a, b} : Finset α) → w ∈ γ → c ∈ γ → h ∉ γ ∧ i ∉ γ := by
      intro w hw hwγ hcγ
      have hwc : w ≠ c := by
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hac
        · exact hbc
      have hcrit : ∀ C ∈ F.clauses, c ∈ C → C ≠ {c, h, i} → ∃ z ∈ C, z ≠ c ∧ z ∈ γ :=
        fun C hC hcC hne ↦ by
          rcases hc_only C hC hcC with rfl | rfl
          · exact ⟨w, (by
              simp only [mem_insert, mem_singleton] at hw ⊢
              rcases hw with rfl | rfl <;> simp), hwc, hwγ⟩
          · exact (hne rfl).elim
      exact ⟨notMem_of_unique_critical_clause ht hγ hcγ hcrit (by simp) hch.symm,
        notMem_of_unique_critical_clause ht hγ hcγ hcrit (by simp) hci.symm⟩
    by_cases haγ : a ∈ γ <;> by_cases hbγ : b ∈ γ <;> by_cases hcγ : c ∈ γ
    · obtain ⟨hdγ, heγ⟩ := hkill_a b (by simp) hbγ haγ
      obtain ⟨hfγ, hgγ⟩ := hkill_b a (by simp) haγ hbγ
      obtain ⟨hhγ, hiγ⟩ := hkill_c a (by simp) haγ hcγ
      refine ⟨⟨{a, b, c}, {d, e, f, g, h, i}, .zero⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
    · obtain ⟨hdγ, heγ⟩ := hkill_a b (by simp) hbγ haγ
      obtain ⟨hfγ, hgγ⟩ := hkill_b a (by simp) haγ hbγ
      refine ⟨⟨{a, b}, {c, d, e, f, g}, .one⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl | rfl | rfl <;> contradiction
    · obtain ⟨hdγ, heγ⟩ := hkill_a c (by simp) hcγ haγ
      obtain ⟨hhγ, hiγ⟩ := hkill_c a (by simp) haγ hcγ
      refine ⟨⟨{a, c}, {b, d, e, h, i}, .one⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl | rfl | rfl <;> contradiction
    · refine ⟨⟨{a}, {b, c}, .twoD⟩, by simp, singleton_subset_iff.mpr haγ, ?_⟩
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_insert, mem_singleton] at hx1
      rcases hx1 with rfl | rfl <;> contradiction
    · obtain ⟨hfγ, hgγ⟩ := hkill_b c (by simp) hcγ hbγ
      obtain ⟨hhγ, hiγ⟩ := hkill_c b (by simp) hbγ hcγ
      refine ⟨⟨{b, c}, {a, f, g, h, i}, .one⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl | rfl | rfl <;> contradiction
    · refine ⟨⟨{b}, {a, c}, .twoD⟩, by simp, singleton_subset_iff.mpr hbγ, ?_⟩
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_insert, mem_singleton] at hx1
      rcases hx1 with rfl | rfl <;> contradiction
    · refine ⟨⟨{c}, {a, b}, .twoD⟩, by simp, singleton_subset_iff.mpr hcγ, ?_⟩
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_insert, mem_singleton] at hx1
      rcases hx1 with rfl | rfl <;> contradiction
    · exfalso
      obtain ⟨x, hxγ, hxC⟩ := hTr.hits h0
      simp only [mem_insert, mem_singleton] at hxC
      rcases hxC with rfl | rfl | rfl <;> contradiction
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_right (x := c) (by simp) (by simp),
        Branch.exclusive_right (x := b) (by simp) (by simp),
        Branch.exclusive_right (x := b) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := b) (by simp) (by simp),
        Branch.exclusive_right (x := c) (by simp) (by simp),
        Branch.exclusive_left (x := b) (by simp) (by simp),
        Branch.exclusive_right (x := a) (by simp) (by simp),
        Branch.exclusive_right (x := a) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_right (x := b) (by simp) (by simp),
        Branch.exclusive_right (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := c) (by simp) (by simp),
        Branch.exclusive_right (x := a) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := b) (by simp) (by simp),
        Branch.exclusive_left (x := c) (by simp) (by simp),
        Branch.exclusive_right (x := a) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := c) (by simp) (by simp),
        Branch.exclusive_right (x := b) (by simp) (by simp)⟩,
      Branch.exclusive_right (x := c) (by simp) (by simp)⟩
  · have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_abc : ({a, b, c} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hbc]; simp [hab, hac]
    have h_afghi : ({a, f, g, h, i} : Finset α).card = 5 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair hhi]
      · simp [hgh, hgi]
      · simp [hfg, hfh, hfi]
      · simp [haf, hag, hah, hai]
    have h_bdehi : ({b, d, e, h, i} : Finset α).card = 5 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair hhi]
      · simp [heh, hei]
      · simp [hde, hdh, hdi]
      · simp [hbd, hbe, hbh, hbi]
    have h_cdefg : ({c, d, e, f, g} : Finset α).card = 5 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair hfg]
      · simp [hef, heg]
      · simp [hde, hdf, hdg]
      · simp [hcd, hce, hcf, hcg]
    have h_defghi : ({d, e, f, g, h, i} : Finset α).card = 6 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_pair hhi]
      · simp [hgh, hgi]
      · simp [hfg, hfh, hfi]
      · simp [hef, heg, heh, hei]
      · simp [hde, hdf, hdg, hdh, hdi]
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h_bc, h_ac, h_ab, h_abc, h_afghi, h_bdehi, h_cdefg,
        h_defghi] <;> norm_num [phiRatio_true, phiRatio_false]

private theorem disjoint_pair_of_notMem [DecidableEq α] {γ : Finset α} {x y : α}
    (hx : x ∉ γ) (hy : y ∉ γ) : Disjoint ({x, y} : Finset α) γ := by
  rw [Finset.disjoint_left]; intro z hz1 hz2
  simp only [mem_insert, mem_singleton] at hz1
  rcases hz1 with rfl | rfl <;> contradiction

/-- Case `P(0, 6a)`: `a` appears uniquely in `{a, b, c}`, while `b` and `c` each have degree `2`
with disjoint outside pairs `{d, e}` and `{f, g}`. -/
theorem branchSpec_phi0_6a [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (hnp : F.NoPairInThree) (hdeg : ∀ v : α, F.deg v ≤ 2)
    {a b c d e f g : α}
    (hdist : ([a, b, c, d, e, f, g] : List α).Nodup)
    (h0 : {a, b, c} ∈ F.clauses) (h1 : {b, d, e} ∈ F.clauses) (h2 : {c, f, g} ∈ F.clauses)
    (hdega : F.deg a ≤ 1) :
    BranchSpec F .zero t
      [ ⟨{a}, {b, c}, .twoD⟩
      , ⟨{b}, {a, c}, .one⟩
      , ⟨{c}, {a, b}, .one⟩
      , ⟨{b, c}, {a, d, e, f, g}, .zero⟩ ] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had, hae, haf, hag⟩,
    ⟨hbc, hbd, hbe, hbf, hbg⟩,
    ⟨hcd, hce, hcf, hcg⟩,
    ⟨hde, hdf, hdg⟩,
    ⟨hef, heg⟩, hfg⟩ := hdist
  have haV : a ∈ F.vars := F.clauses_subset _ h0 (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ h0 (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ h0 (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have hfV : f ∈ F.vars := F.clauses_subset _ h2 (by simp)
  have hgV : g ∈ F.vars := F.clauses_subset _ h2 (by simp)
  have hne01 : ({a, b, c} : Finset α) ≠ {b, d, e} := fun h' ↦ by
    have : a ∈ ({b, d, e} : Finset α) := h' ▸ by simp
    simp [hab, had, hae] at this
  have hne02 : ({a, b, c} : Finset α) ≠ {c, f, g} := fun h' ↦ by
    have : a ∈ ({c, f, g} : Finset α) := h' ▸ by simp
    simp [hac, haf, hag] at this
  have hb_only : ∀ C ∈ F.clauses, b ∈ C → C = {a, b, c} ∨ C = {b, d, e} := fun C hC hbC ↦
    mem_two_clauses_of_deg_two (hdeg b) h0 (by simp) h1 (by simp) hne01 hC hbC
  have hc_only : ∀ C ∈ F.clauses, c ∈ C → C = {a, b, c} ∨ C = {c, f, g} := fun C hC hcC ↦
    mem_two_clauses_of_deg_two (hdeg c) h0 (by simp) h2 (by simp) hne02 hC hcC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl
    · exact validBranch_twoD_of_clauses (by simp [haV])
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by simp [hab, hac]) (by simp) hnp hde hfg hdf hdg hef heg
        h1 (by simp [hab, had, hae])
        (pair_sdiff_eq_of_notMem (by simp) (by simp [hbd.symm, hcd.symm])
          (by simp [hbe.symm, hce.symm]))
        h2 (by simp [hac, haf, hag])
        (pair_sdiff_eq_of_notMem (by simp) (by simp [hbf.symm, hcf.symm])
          (by simp [hbg.symm, hcg.symm]))
    · refine validBranch_one_of_clause (by simp [hbV])
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by simp [hab.symm, hbc]) (by simp) h2 (by simp [hbc, hbf, hbg]) ?_
      have heq : ({c, f, g} : Finset α) \ {a, c} = {f, g} :=
        pair_sdiff_eq_of_notMem (by simp) (by simp [haf.symm, hcf.symm])
          (by simp [hag.symm, hcg.symm])
      rw [heq, card_pair hfg]
    · refine validBranch_one_of_clause (by simp [hcV])
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by simp [hac.symm, hbc.symm]) (by simp) h1 (by simp [hbc.symm, hcd, hce]) ?_
      have heq : ({b, d, e} : Finset α) \ {a, b} = {d, e} :=
        pair_sdiff_eq_of_notMem (by simp) (by simp [had.symm, hbd.symm])
          (by simp [hae.symm, hbe.symm])
      rw [heq, card_pair hde]
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl | rfl | rfl | rfl <;>
            contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · have hbγ : b ∉ γ := fun hbγ ↦ notMem_of_forall_mem_exists_other ht hγ (fun C hC haC ↦ by
        rw [eq_of_mem_deg_one hdega h0 (by simp) hC haC]
        exact ⟨b, by simp, hab.symm, hbγ⟩) haγ
      have hcγ : c ∉ γ := fun hcγ ↦ notMem_of_forall_mem_exists_other ht hγ (fun C hC haC ↦ by
        rw [eq_of_mem_deg_one hdega h0 (by simp) hC haC]
        exact ⟨c, by simp, hac.symm, hcγ⟩) haγ
      refine ⟨⟨{a}, {b, c}, .twoD⟩, by simp, singleton_subset_iff.mpr haγ, ?_⟩
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_insert, mem_singleton] at hx1
      rcases hx1 with rfl | rfl <;> contradiction
    · by_cases hbγ : b ∈ γ <;> by_cases hcγ : c ∈ γ
      · have hcrit_b : ∀ C ∈ F.clauses, b ∈ C → C ≠ {b, d, e} → ∃ z ∈ C, z ≠ b ∧ z ∈ γ :=
          fun C hC hbC hne ↦ by
            rcases hb_only C hC hbC with rfl | rfl
            · exact ⟨c, by simp, hbc.symm, hcγ⟩
            · exact (hne rfl).elim
        have hcrit_c : ∀ C ∈ F.clauses, c ∈ C → C ≠ {c, f, g} → ∃ z ∈ C, z ≠ c ∧ z ∈ γ :=
          fun C hC hcC hne ↦ by
            rcases hc_only C hC hcC with rfl | rfl
            · exact ⟨b, by simp, hbc, hbγ⟩
            · exact (hne rfl).elim
        have hdγ := notMem_of_unique_critical_clause ht hγ hbγ hcrit_b
          (by simp) hbd.symm
        have heγ := notMem_of_unique_critical_clause ht hγ hbγ hcrit_b
          (by simp) hbe.symm
        have hfγ := notMem_of_unique_critical_clause ht hγ hcγ hcrit_c
          (by simp) hcf.symm
        have hgγ := notMem_of_unique_critical_clause ht hγ hcγ hcrit_c
          (by simp) hcg.symm
        refine ⟨⟨{b, c}, {a, d, e, f, g}, .zero⟩, by simp, ?_, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1
          rcases hx1 with rfl | rfl | rfl | rfl | rfl <;> contradiction
      · exact ⟨⟨{b}, {a, c}, .one⟩, by simp, singleton_subset_iff.mpr hbγ,
          disjoint_pair_of_notMem haγ hcγ⟩
      · exact ⟨⟨{c}, {a, b}, .one⟩, by simp, singleton_subset_iff.mpr hcγ,
          disjoint_pair_of_notMem haγ hbγ⟩
      · exfalso
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits h0
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl | rfl <;> contradiction
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := b) (by simp) (by simp),
        Branch.exclusive_right (x := c) (by simp) (by simp)⟩,
      Branch.exclusive_right (x := b) (by simp) (by simp)⟩
  · have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_adefg : ({a, d, e, f, g} : Finset α).card = 5 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair hfg]
      · simp [hef, heg]
      · simp [hde, hdf, hdg]
      · simp [had, hae, haf, hag]
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h_bc, h_ac, h_ab, h_adefg] <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(0, 6b)`: `a` and `b` both appear uniquely in `{a, b, c}`. -/
theorem branchSpec_phi0_6b [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : {a, b, c} ∈ F.clauses) (hdega : F.deg a ≤ 1) (hdegb : F.deg b ≤ 1) :
    BranchSpec F .zero t
      [⟨{c}, {a, b}, .zero⟩, ⟨{a}, {b, c}, .zero⟩, ⟨{b}, {a, c}, .zero⟩] := by
  have haV : a ∈ F.vars := F.clauses_subset _ h0 (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ h0 (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ h0 (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · exact validBranch_zero (by simp [hcV])
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption) (by simp [hac.symm, hbc.symm]) (by simp)
    · exact validBranch_zero (by simp [haV])
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption) (by simp [hab, hac]) (by simp)
    · exact validBranch_zero (by simp [hbV])
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption) (by simp [hab.symm, hbc]) (by simp)
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · have hbγ : b ∉ γ := fun hbγ ↦ notMem_of_forall_mem_exists_other ht hγ (fun C hC haC ↦ by
        rw [eq_of_mem_deg_one hdega h0 (by simp) hC haC]; exact ⟨b, by simp, hab.symm, hbγ⟩) haγ
      have hcγ : c ∉ γ := fun hcγ ↦ notMem_of_forall_mem_exists_other ht hγ (fun C hC haC ↦ by
        rw [eq_of_mem_deg_one hdega h0 (by simp) hC haC]; exact ⟨c, by simp, hac.symm, hcγ⟩) haγ
      exact ⟨⟨{a}, {b, c}, .zero⟩, by simp, singleton_subset_iff.mpr haγ,
        disjoint_pair_of_notMem hbγ hcγ⟩
    · by_cases hbγ : b ∈ γ
      · have hcγ : c ∉ γ := fun hcγ ↦ notMem_of_forall_mem_exists_other ht hγ (fun C hC hbC ↦ by
          rw [eq_of_mem_deg_one hdegb h0 (by simp) hC hbC]; exact ⟨c, by simp, hbc.symm, hcγ⟩) hbγ
        exact ⟨⟨{b}, {a, c}, .zero⟩, by simp, singleton_subset_iff.mpr hbγ,
          disjoint_pair_of_notMem haγ hcγ⟩
      · have hcγ : c ∈ γ := hTr.mem_third_of_triple h0 haγ hbγ
        exact ⟨⟨{c}, {a, b}, .zero⟩, by simp, singleton_subset_iff.mpr hcγ,
          disjoint_pair_of_notMem haγ hbγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := c) (by simp) (by simp),
        Branch.exclusive_left (x := c) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := a) (by simp) (by simp)⟩
  · have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h_ab, h_bc, h_ac] <;> norm_num [phiRatio_true, phiRatio_false]


end Papers.arxiv_2601_04072
