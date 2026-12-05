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
# Computable Branching Selector for Formula Type `2d` (`Φ_{2d}`)

This module defines the computable branching/promotion selector `selectActionPhi2d`
(`UpperBounds/twodisjoint/phi2d.tex`) and proves its full `BranchActionSpec` soundness certificate.

## Main definitions

- `selectActionPhi2d`: computable branching/promotion selector for cleaned monotone 3-CNFs in
  family `2d`.

## Main results

- `selectActionPhi2d_spec`: full `BranchActionSpec` soundness certificate for Type `2d`.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF

variable {α : Type*}

private theorem pair_sdiff_single_2d [DecidableEq α] {a x y : α} {neg : Finset α}
    (ha : a ∈ neg) (hx : x ∉ neg) (hy : y ∉ neg) :
    ({a, x, y} : Finset α) \ neg = {x, y} := by
  ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hne⟩
    · exact (hne ha).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), hx⟩
    · exact ⟨Or.inr (Or.inr rfl), hy⟩


/-! ### Computable Selector for Type `2d` -/

/-- Helper for `P(2d, 1)` once a vertex `a ∈ {a, b}` with `3 ≤ F.deg a` is identified alongside
disjoint `{c, d}`. -/
private def branchPhi2d_deg3 [LinearOrder α] (F : MonotoneCNF α) (a b c d : α) :
    BranchAction α :=
  match findClause F fun C ↦ decide (a ∈ C ∧ C ≠ {a, b}) with
  | none => .branch []
  | some C₁ =>
    match findClause F fun C ↦ decide (a ∈ C ∧ C ≠ {a, b} ∧ C ≠ C₁) with
    | none => .branch []
    | some C₂ =>
      if c ∈ C₁ ∧ c ∈ C₂ then
        match oneElem ((C₁.erase a).erase c), oneElem ((C₂.erase a).erase c) with
        | some f, some h =>
          .branch [⟨{a}, ∅, .one⟩, ⟨{b, d, f, h}, {a, c}, .zero⟩, ⟨{b, c}, {a}, .zero⟩]
        | _, _ => .branch []
      else if d ∈ C₁ ∧ d ∈ C₂ then
        match oneElem ((C₁.erase a).erase d), oneElem ((C₂.erase a).erase d) with
        | some f, some h =>
          .branch [⟨{a}, ∅, .one⟩, ⟨{b, c, f, h}, {a, d}, .zero⟩, ⟨{b, d}, {a}, .zero⟩]
        | _, _ => .branch []
      else
        .branch [⟨{a}, ∅, .one⟩, ⟨{b}, {a}, .three⟩]

/-- Helper for `P(2d, 3)` when two clauses `{a, e, f}` and `{b, e, f}` share `{e, f}` on the same
2-clause `{a, b}`. -/
private def branchPhi2d_samePair [LinearOrder α] (F : MonotoneCNF α) (a b c d e f : α) :
    BranchAction α :=
  if F.deg e ≤ 2 then
    .branch
      [ ⟨{a, f}, {b, e}, .one⟩, ⟨{a, e}, {b, f}, .one⟩
      , ⟨{b, f}, {a, e}, .one⟩, ⟨{b, e}, {a, f}, .one⟩
      , ⟨{a, b}, {e, f}, .one⟩ ]
  else if F.deg f ≤ 2 then
    .branch
      [ ⟨{a, e}, {b, f}, .one⟩, ⟨{a, f}, {b, e}, .one⟩
      , ⟨{b, e}, {a, f}, .one⟩, ⟨{b, f}, {a, e}, .one⟩
      , ⟨{a, b}, {f, e}, .one⟩ ]
  else
    match findClause F fun C ↦ decide (e ∈ C ∧ C ≠ {a, e, f} ∧ C ≠ {b, e, f}) with
    | some Ce =>
      let j := typeTwoChoice {c, d} (Ce.erase e)
      .branch
        [ ⟨{a, e}, {b}, .one⟩, ⟨{a, f}, {b, e}, j⟩
        , ⟨{b, e}, {a}, .one⟩, ⟨{b, f}, {a, e}, j⟩
        , ⟨{a, b}, {e, f}, j⟩ ]
    | none => .branch []

/-- Computable branching/promotion selector for a cleaned monotone 3-CNF `F` of Type `2d`
(`UpperBounds/twodisjoint/phi2d.tex`). -/
def selectActionPhi2d [LinearOrder α] (F : MonotoneCNF α) : BranchAction α :=
  match findPair F.vars fun a b ↦
      decide (a < b ∧ {a, b} ∈ F.clauses) &&
        (findPair F.vars fun c d ↦
          decide (c < d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ {c, d} ∈ F.clauses)).isSome with
  | none => .branch []
  | some (a, b) =>
    match findPair F.vars fun c d ↦
        decide (c < d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ {c, d} ∈ F.clauses) with
    | none => .branch []
    | some (c, d) =>
      -- Promote to Type `3` if any third 2-clause exists.
      if (findPair F.vars fun u v ↦
          decide (u < v ∧ {u, v} ∈ F.clauses ∧ ({u, v} : Finset α) ≠ {a, b} ∧
            ({u, v} : Finset α) ≠ {c, d})).isSome then
        .promote .three
      -- P(2d, 1): some variable in `{a, b, c, d}` has degree `≥ 3`.
      else if 3 ≤ F.deg a then branchPhi2d_deg3 F a b c d
      else if 3 ≤ F.deg b then branchPhi2d_deg3 F b a c d
      else if 3 ≤ F.deg c then branchPhi2d_deg3 F c d a b
      else if 3 ≤ F.deg d then branchPhi2d_deg3 F d c a b
      -- P(2d, 2): some clause meets both `{a, b}` and `{c, d}`.
      else if (findClause F fun C ↦ decide (a ∈ C ∧ c ∈ C)).isSome then
        .branch [⟨{a}, ∅, .one⟩, ⟨{b}, {a}, .twoO⟩]
      else if (findClause F fun C ↦ decide (a ∈ C ∧ d ∈ C)).isSome then
        .branch [⟨{a}, ∅, .one⟩, ⟨{b}, {a}, .twoO⟩]
      else if (findClause F fun C ↦ decide (b ∈ C ∧ c ∈ C)).isSome then
        .branch [⟨{b}, ∅, .one⟩, ⟨{a}, {b}, .twoO⟩]
      else if (findClause F fun C ↦ decide (b ∈ C ∧ d ∈ C)).isSome then
        .branch [⟨{b}, ∅, .one⟩, ⟨{a}, {b}, .twoO⟩]
      -- P(2d, 4): some variable in `{a, b, c, d}` has degree `1`.
      else if F.deg a = 1 then .branch [⟨{a}, {b}, .one⟩, ⟨{b}, {a}, .one⟩]
      else if F.deg b = 1 then .branch [⟨{b}, {a}, .one⟩, ⟨{a}, {b}, .one⟩]
      else if F.deg c = 1 then .branch [⟨{c}, {d}, .one⟩, ⟨{d}, {c}, .one⟩]
      else if F.deg d = 1 then .branch [⟨{d}, {c}, .one⟩, ⟨{c}, {d}, .one⟩]
      else
        -- All four have degree 2; extract their unique outside 3-clauses.
        match findClause F fun C ↦ decide (a ∈ C ∧ C ≠ {a, b}),
            findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b}),
            findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {c, d}),
            findClause F fun C ↦ decide (d ∈ C ∧ C ≠ {c, d}) with
        | some Ca, some Cb, some Cc, some Cd =>
          let Pa := Ca.erase a
          let Pb := Cb.erase b
          let Pc := Cc.erase c
          let Pd := Cd.erase d
          -- P(2d, 3a): shared pair across `{a, b}` and `{c, d}`.
          if Pa = Pc then
            .branch [⟨{a, d}, {b, c}, .one⟩, ⟨{b, c}, {a, d}, .one⟩,
              ⟨{b, d}, {a, c}, .one⟩, ⟨{a, c}, ∅, .zero⟩]
          else if Pa = Pd then
            .branch [⟨{a, c}, {b, d}, .one⟩, ⟨{b, d}, {a, c}, .one⟩,
              ⟨{b, c}, {a, d}, .one⟩, ⟨{a, d}, ∅, .zero⟩]
          else if Pb = Pc then
            .branch [⟨{b, d}, {a, c}, .one⟩, ⟨{a, c}, {b, d}, .one⟩,
              ⟨{a, d}, {b, c}, .one⟩, ⟨{b, c}, ∅, .zero⟩]
          else if Pb = Pd then
            .branch [⟨{b, c}, {a, d}, .one⟩, ⟨{a, d}, {b, c}, .one⟩,
              ⟨{a, c}, {b, d}, .one⟩, ⟨{b, d}, ∅, .zero⟩]
          -- P(2d, 3b/c): shared pair within `{a, b}` or `{c, d}`.
          else if Pa = Pb then
            match twoElems Pa with
            | some (e, f) => branchPhi2d_samePair F a b c d e f
            | none => .branch []
          else if Pc = Pd then
            match twoElems Pc with
            | some (e, f) => branchPhi2d_samePair F c d a b e f
            | none => .branch []
          -- P(2d, 5): `Pa ≠ Pb`, disjoint from `{a, b, c, d}`.
          else
            match twoElems Pa, twoElems Pb with
            | some (e, f), some (g, h) =>
              .branch [⟨{a}, {b}, .twoD⟩, ⟨{b}, {a}, .twoD⟩, ⟨{a, b}, {e, f, g, h}, .one⟩]
            | _, _ => .branch []
        | _, _, _, _ => .branch []

/-! ### Private Proof Helpers for `selectActionPhi2d_spec` -/

private theorem branchPhi2d_deg3_spec [LinearOrder α] {F : MonotoneCNF α} {t : ℕ}
    (hk : F.IsKCNF 3) (hclut : F.IsClutter) (hnp : F.NoPairInThree)
    {a b c d : α} (hdist : ([a, b, c, d] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses)
    (honly2 : ∀ C ∈ F.clauses, C ≠ {a, b} → C ≠ {c, d} → C.card = 3)
    (hdeg3 : 3 ≤ F.deg a) :
    BranchActionSpec F .twoD t (branchPhi2d_deg3 F a b c d) := by
  have hdist_orig := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hdist
  unfold branchPhi2d_deg3
  have hne1 : ∃ C₁ ∈ F.clauses, a ∈ C₁ ∧ C₁ ≠ {a, b} := by
    have hgt : 1 < (F.clauses.filter fun C ↦ a ∈ C).card := by rw [← deg_eq]; omega
    obtain ⟨C, hC, hne⟩ := Finset.exists_mem_ne hgt {a, b}
    exact ⟨C, (mem_filter.mp hC).1, (mem_filter.mp hC).2, hne⟩
  cases hC₁ : findClause F fun C ↦ decide (a ∈ C ∧ C ≠ {a, b}) with
  | none =>
    exfalso
    obtain ⟨C, hCF, haC, hne⟩ := hne1
    have hf := findClause_eq_none hk hC₁ hCF
    simp [haC, hne] at hf
  | some C₁ =>
    obtain ⟨hC₁F, hC₁P⟩ := findClause_eq_some hC₁
    simp only [decide_eq_true_eq] at hC₁P
    obtain ⟨ha1, hC₁_ne_ab⟩ := hC₁P
    have hne2 : ∃ C₂ ∈ F.clauses, a ∈ C₂ ∧ C₂ ≠ {a, b} ∧ C₂ ≠ C₁ := by
      by_contra hall; push Not at hall
      have hsub : (F.clauses.filter fun C ↦ a ∈ C) ⊆ {({a, b} : Finset α), C₁} := by
        intro C hC; rw [mem_filter] at hC
        simp only [mem_insert, mem_singleton]
        by_cases h1 : C = {a, b}
        · exact Or.inl h1
        · exact Or.inr (hall C hC.1 hC.2 h1)
      have hle := (card_le_card hsub).trans card_le_two
      rw [← deg_eq] at hle; omega
    cases hC₂ : findClause F fun C ↦ decide (a ∈ C ∧ C ≠ {a, b} ∧ C ≠ C₁) with
    | none =>
      exfalso
      obtain ⟨C, hCF, haC, hne_ab, hne_1⟩ := hne2
      have hf := findClause_eq_none hk hC₂ hCF
      simp [haC, hne_ab, hne_1] at hf
    | some C₂ =>
      obtain ⟨hC₂F, hC₂P⟩ := findClause_eq_some hC₂
      simp only [decide_eq_true_eq] at hC₂P
      obtain ⟨ha2, hC₂_ne_ab, hC₂_ne_1⟩ := hC₂P
      have hC₁_ne_cd : C₁ ≠ {c, d} := fun h ↦ by
        have : a ∈ ({c, d} : Finset α) := h ▸ ha1; simp [hac, had] at this
      have hC₂_ne_cd : C₂ ≠ {c, d} := fun h ↦ by
        have : a ∈ ({c, d} : Finset α) := h ▸ ha2; simp [hac, had] at this
      have hC₁3 : C₁.card = 3 := honly2 C₁ hC₁F hC₁_ne_ab hC₁_ne_cd
      have hC₂3 : C₂.card = 3 := honly2 C₂ hC₂F hC₂_ne_ab hC₂_ne_cd
      have hb1 : b ∉ C₁ := notMem_of_clutter_pair hclut habF hC₁F hC₁_ne_ab ha1
      have hb2 : b ∉ C₂ := notMem_of_clutter_pair hclut habF hC₂F hC₂_ne_ab ha2
      have hcd1 : C₁ \ {a} ≠ {c, d} := fun h ↦ by
        have hsub : ({c, d} : Finset α) ⊆ C₁ := h ▸ sdiff_subset
        exact hC₁_ne_cd ((isClutter_iff.mp hclut) {c, d} hcdF C₁ hC₁F hsub).symm
      have hcd2 : C₂ \ {a} ≠ {c, d} := fun h ↦ by
        have hsub : ({c, d} : Finset α) ⊆ C₂ := h ▸ sdiff_subset
        exact hC₂_ne_cd ((isClutter_iff.mp hclut) {c, d} hcdF C₂ hC₂F hsub).symm
      simp only [hC₂]
      split_ifs with hc12 hd12
      · -- Common vertex `c`
        obtain ⟨hc1, hc2⟩ := hc12
        have hcard1 : ((C₁.erase a).erase c).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hac.symm, hc1⟩), card_erase_of_mem ha1, hC₁3]
        have hcard2 : ((C₂.erase a).erase c).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hac.symm, hc2⟩), card_erase_of_mem ha2, hC₂3]
        obtain ⟨f, hf_eq, hf_set⟩ := oneElem_of_card_one hcard1
        obtain ⟨h, hh_eq, hh_set⟩ := oneElem_of_card_one hcard2
        have hfmem : f ∈ (C₁.erase a).erase c := hf_set ▸ mem_singleton_self f
        have hhmem : h ∈ (C₂.erase a).erase c := hh_set ▸ mem_singleton_self h
        have hfc : f ≠ c := (mem_erase.mp hfmem).1
        have hfa : f ≠ a := (mem_erase.mp (mem_erase.mp hfmem).2).1
        have hf1 : f ∈ C₁ := (mem_erase.mp (mem_erase.mp hfmem).2).2
        have hhc : h ≠ c := (mem_erase.mp hhmem).1
        have hha : h ≠ a := (mem_erase.mp (mem_erase.mp hhmem).2).1
        have hh2 : h ∈ C₂ := (mem_erase.mp (mem_erase.mp hhmem).2).2
        have hC₁_eq : C₁ = {a, c, f} := by
          rw [← insert_erase ha1, ← insert_erase (mem_erase.mpr ⟨hac.symm, hc1⟩), hf_set]
        have hC₂_eq : C₂ = {a, c, h} := by
          rw [← insert_erase ha2, ← insert_erase (mem_erase.mpr ⟨hac.symm, hc2⟩), hh_set]
        have hfb : f ≠ b := fun h' ↦ hb1 (h' ▸ hf1)
        have hhb : h ≠ b := fun h' ↦ hb2 (h' ▸ hh2)
        have hfd : f ≠ d := fun h' ↦ hcd1 (by
          rw [hC₁_eq, h', pair_sdiff_single_2d (by simp) (by simp [hac.symm]) (by simp [had.symm])])
        have hhd : h ≠ d := fun h' ↦ hcd2 (by
          rw [hC₂_eq, h', pair_sdiff_single_2d (by simp) (by simp [hac.symm]) (by simp [had.symm])])
        have hfh : f ≠ h := fun h' ↦ hC₂_ne_1 (by rw [hC₁_eq, hC₂_eq, h'])
        have hdist6 : ([a, b, d, c, f, h] : List α).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hab, had, hac, hfa.symm, hha.symm⟩, ⟨hbd, hbc, hfb.symm, hhb.symm⟩,
            ⟨hcd.symm, hfd.symm, hhd.symm⟩, ⟨hfc.symm, hhc.symm⟩, hfh⟩
        simp only [hf_eq, hh_eq, branchActionSpec_branch_iff]
        exact branchSpec_phi2d_1b hdist6 habF (pair_comm c d ▸ hcdF)
          (hC₁_eq ▸ hC₁F) (hC₂_eq ▸ hC₂F)
      · -- Common vertex `d`
        obtain ⟨hd1, hd2⟩ := hd12
        have hcard1 : ((C₁.erase a).erase d).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨had.symm, hd1⟩), card_erase_of_mem ha1, hC₁3]
        have hcard2 : ((C₂.erase a).erase d).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨had.symm, hd2⟩), card_erase_of_mem ha2, hC₂3]
        obtain ⟨f, hf_eq, hf_set⟩ := oneElem_of_card_one hcard1
        obtain ⟨h, hh_eq, hh_set⟩ := oneElem_of_card_one hcard2
        have hfmem : f ∈ (C₁.erase a).erase d := hf_set ▸ mem_singleton_self f
        have hhmem : h ∈ (C₂.erase a).erase d := hh_set ▸ mem_singleton_self h
        have hfd : f ≠ d := (mem_erase.mp hfmem).1
        have hfa : f ≠ a := (mem_erase.mp (mem_erase.mp hfmem).2).1
        have hf1 : f ∈ C₁ := (mem_erase.mp (mem_erase.mp hfmem).2).2
        have hhd : h ≠ d := (mem_erase.mp hhmem).1
        have hha : h ≠ a := (mem_erase.mp (mem_erase.mp hhmem).2).1
        have hh2 : h ∈ C₂ := (mem_erase.mp (mem_erase.mp hhmem).2).2
        have hC₁_eq : C₁ = {a, d, f} := by
          rw [← insert_erase ha1, ← insert_erase (mem_erase.mpr ⟨had.symm, hd1⟩), hf_set]
        have hC₂_eq : C₂ = {a, d, h} := by
          rw [← insert_erase ha2, ← insert_erase (mem_erase.mpr ⟨had.symm, hd2⟩), hh_set]
        have hfb : f ≠ b := fun h' ↦ hb1 (h' ▸ hf1)
        have hhb : h ≠ b := fun h' ↦ hb2 (h' ▸ hh2)
        have hfc : f ≠ c := fun h' ↦ hcd1 (by
          rw [hC₁_eq, h', pair_sdiff_single_2d (by simp) (by simp [had.symm]) (by simp [hac.symm]),
            pair_comm])
        have hhc : h ≠ c := fun h' ↦ hcd2 (by
          rw [hC₂_eq, h', pair_sdiff_single_2d (by simp) (by simp [had.symm]) (by simp [hac.symm]),
            pair_comm])
        have hfh : f ≠ h := fun h' ↦ hC₂_ne_1 (by rw [hC₁_eq, hC₂_eq, h'])
        have hdist6 : ([a, b, c, d, f, h] : List α).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hab, hac, had, hfa.symm, hha.symm⟩, ⟨hbc, hbd, hfb.symm, hhb.symm⟩,
            ⟨hcd, hfc.symm, hhc.symm⟩, ⟨hfd.symm, hhd.symm⟩, hfh⟩
        simp only [hf_eq, hh_eq, branchActionSpec_branch_iff]
        exact branchSpec_phi2d_1b hdist6 habF hcdF (hC₁_eq ▸ hC₁F) (hC₂_eq ▸ hC₂F)
      · -- No common vertex
        rw [branchActionSpec_branch_iff]
        refine branchSpec_phi2d_1a hnp hdist_orig habF hcdF hC₁F hC₂F hC₁3 hC₂3 hC₂_ne_1.symm
          ha1 ha2 hb1 hb2 hcd1 hcd2 ?_
        intro w ⟨hw1, hw2, hwcd⟩
        rw [mem_sdiff] at hw1 hw2
        simp only [mem_insert, mem_singleton] at hwcd
        rcases hwcd with rfl | rfl
        · exact hc12 ⟨hw1.1, hw2.1⟩
        · exact hd12 ⟨hw1.1, hw2.1⟩

private theorem branchPhi2d_samePair_spec [LinearOrder α] {F : MonotoneCNF α} {t : ℕ}
    (hk : F.IsKCNF 3) (hclut : F.IsClutter) (hnp : F.NoPairInThree) (ht : F.IsThreshold t)
    {a b c d e f : α} (hdist : ([a, b, c, d, e, f] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses)
    (haef : {a, e, f} ∈ F.clauses) (hbef : {b, e, f} ∈ F.clauses)
    (hdega : F.deg a ≤ 2) (hdegb : F.deg b ≤ 2)
    (honly2 : ∀ C ∈ F.clauses, C ≠ {a, b} → C ≠ {c, d} → C.card = 3) :
    BranchActionSpec F .twoD t (branchPhi2d_samePair F a b c d e f) := by
  have hdist_orig := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
    ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := hdist
  unfold branchPhi2d_samePair
  split_ifs with hdege hdegf
  · rw [branchActionSpec_branch_iff]
    exact branchSpec_phi2d_3b ht hdist_orig habF hcdF haef hbef hdega hdege
  · rw [branchActionSpec_branch_iff]
    have hdist' : ([a, b, c, d, f, e] : List α).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hab, hac, had, haf, hae⟩, ⟨hbc, hbd, hbf, hbe⟩,
        ⟨hcd, hcf, hce⟩, ⟨hdf, hde⟩, hef.symm⟩
    have haef' : {a, f, e} ∈ F.clauses := by
      convert haef using 1; ext x; simp [or_comm]
    have hbef' : {b, f, e} ∈ F.clauses := by
      convert hbef using 1; ext x; simp [or_comm]
    exact branchSpec_phi2d_3b ht hdist' habF hcdF haef' hbef' hdega hdegf
  · push Not at hdege hdegf
    have hex : ∃ C ∈ F.clauses, e ∈ C ∧ C ≠ {a, e, f} ∧ C ≠ {b, e, f} := by
      by_contra hall; push Not at hall
      have hsub : (F.clauses.filter fun C ↦ e ∈ C) ⊆ {({a, e, f} : Finset α), {b, e, f}} := by
        intro C hC; rw [mem_filter] at hC
        simp only [mem_insert, mem_singleton]
        by_cases h1 : C = {a, e, f}
        · exact Or.inl h1
        · exact Or.inr (hall C hC.1 hC.2 h1)
      have hle := (card_le_card hsub).trans card_le_two
      rw [← deg_eq] at hle; omega
    cases hCe : findClause F fun C ↦ decide (e ∈ C ∧ C ≠ {a, e, f} ∧ C ≠ {b, e, f}) with
    | none =>
      exfalso
      obtain ⟨C, hCF, heC, hne1, hne2⟩ := hex
      have hf := findClause_eq_none hk hCe hCF
      simp [heC, hne1, hne2] at hf
    | some Ce =>
      obtain ⟨hCeF, hCeP⟩ := findClause_eq_some hCe
      simp only [decide_eq_true_eq] at hCeP
      obtain ⟨heCe, hCe_ne_a, hCe_ne_b⟩ := hCeP
      have hCe_ne_ab : Ce ≠ {a, b} := fun h ↦ by
        have : e ∈ ({a, b} : Finset α) := h ▸ heCe; simp [hae.symm, hbe.symm] at this
      have hCe_ne_cd : Ce ≠ {c, d} := fun h ↦ by
        have : e ∈ ({c, d} : Finset α) := h ▸ heCe; simp [hce.symm, hde.symm] at this
      have hCe3 : Ce.card = 3 := honly2 Ce hCeF hCe_ne_ab hCe_ne_cd
      have hne_a : ({a, b} : Finset α) ≠ {a, e, f} := fun h ↦ by
        have : b ∈ ({a, e, f} : Finset α) := h ▸ (by simp); simp [hab.symm, hbe, hbf] at this
      have hne_b : ({a, b} : Finset α) ≠ {b, e, f} := fun h ↦ by
        have : a ∈ ({b, e, f} : Finset α) := h ▸ (by simp); simp [hab, hae, haf] at this
      have haCe : a ∉ Ce := fun ha' ↦ by
        rcases mem_two_of_deg_two hdega habF (by simp) haef (by simp) hne_a hCeF ha' with
          rfl | rfl <;> contradiction
      have hbCe : b ∉ Ce := fun hb' ↦ by
        rcases mem_two_of_deg_two hdegb habF (by simp) hbef (by simp) hne_b hCeF hb' with
          rfl | rfl <;> contradiction
      have hfCe : f ∉ Ce := fun hf' ↦ by
        have hne_ab : ({a, e, f} : Finset α) ≠ {b, e, f} := fun h ↦ by
          have : a ∈ ({b, e, f} : Finset α) := h ▸ (by simp); simp [hab, hae, haf] at this
        have hsub : ({({a, e, f} : Finset α), {b, e, f}, Ce} : Finset (Finset α)) ⊆
            F.clauses.filter fun C ↦ e ∈ C ∧ f ∈ C := by
          intro C hC; simp only [mem_insert, mem_singleton] at hC
          rcases hC with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨haef, by simp, by simp⟩
          · exact mem_filter.mpr ⟨hbef, by simp, by simp⟩
          · exact mem_filter.mpr ⟨hCeF, heCe, hf'⟩
        have h3 := card_le_card hsub
        rw [card_insert_of_notMem, card_pair hCe_ne_b.symm] at h3
        · have := (noPairInThree_iff.mp hnp) e f hef; omega
        · simp [hne_ab, hCe_ne_a.symm]
      rw [branchActionSpec_branch_iff]
      exact branchSpec_phi2d_3c ht hnp hclut hdist_orig habF hcdF haef hbef hdega hCeF hCe3
        heCe haCe hbCe hfCe

/-- Soundness of `selectActionPhi2d`: on every cleaned `t`-threshold monotone 3-CNF `F` in family
`2d`, `selectActionPhi2d F` satisfies `BranchActionSpec F .twoD t`. -/
theorem selectActionPhi2d_spec [LinearOrder α] {F : MonotoneCNF α} {t : ℕ}
    (hclean : F.IsClean3) (ht : F.IsThreshold t) (hfam : F.InFamily .twoD) :
    BranchActionSpec F .twoD t (selectActionPhi2d F) := by
  obtain ⟨hk, hge2, hclut⟩ := isClean3_iff.mp hclean
  obtain ⟨h2d, hnp⟩ := inFamily_twoD_iff.mp hfam
  unfold selectActionPhi2d
  -- Extract disjoint `{a, b}` and `{c, d}`
  cases h1 : findPair F.vars fun a b ↦
      decide (a < b ∧ {a, b} ∈ F.clauses) &&
        (findPair F.vars fun c d ↦
          decide (c < d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ {c, d} ∈ F.clauses)).isSome with
  | none =>
    exfalso
    rw [hasType_twoD_iff] at h2d
    obtain ⟨x, y, u, v, hxy, huv, hxu, hxv, hyu, hyv, hxyF, huvF⟩ := h2d
    obtain ⟨a, b, -, hab, heq1⟩ := twoElems_of_card_two (card_pair hxy)
    obtain ⟨c, d, -, hcd, heq2⟩ := twoElems_of_card_two (card_pair huv)
    have habF : {a, b} ∈ F.clauses := heq1 ▸ hxyF
    have hcdF : {c, d} ∈ F.clauses := heq2 ▸ huvF
    have hdisj_ab_cd : Disjoint ({a, b} : Finset α) {c, d} := by
      rw [← heq1, ← heq2, Finset.disjoint_left]
      intro z hz1 hz2
      simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> contradiction
    have hna : ∀ p ∈ ({c, d} : Finset α), ∀ q ∈ ({a, b} : Finset α), p ≠ q :=
      fun p hp q hq heq ↦ Finset.disjoint_left.mp hdisj_ab_cd (heq ▸ hq) hp
    have hinner : (findPair F.vars fun c d ↦
        decide (c < d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ {c, d} ∈ F.clauses)).isSome = true := by
      cases hf2 : findPair F.vars fun c d ↦
          decide (c < d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ {c, d} ∈ F.clauses) with
      | some _ => rfl
      | none =>
        have h' := findPair_eq_none hf2 (F.clauses_subset _ hcdF (by simp : c ∈ _))
          (F.clauses_subset _ hcdF (by simp : d ∈ _))
        simp [hcd, hna c (by simp) a (by simp), hna c (by simp) b (by simp),
          hna d (by simp) a (by simp), hna d (by simp) b (by simp), hcdF] at h'
    have hf := findPair_eq_none h1 (F.clauses_subset _ habF (by simp : a ∈ _))
      (F.clauses_subset _ habF (by simp : b ∈ _))
    simp only [hab, habF, and_self, decide_true, Bool.true_and, hinner] at hf
    exact Bool.noConfusion hf
  | some ab =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨haV, hbV, h1P⟩ := findPair_eq_some h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1P
    obtain ⟨⟨hab_lt, habF⟩, h2some⟩ := h1P
    obtain ⟨⟨c, d⟩, h2⟩ := Option.isSome_iff_exists.mp h2some
    simp only [h2]
    obtain ⟨hcV, hdV, h2P⟩ := findPair_eq_some h2
    simp only [decide_eq_true_eq] at h2P
    obtain ⟨hcd_lt, hca, hcb, hda, hdb, hcdF⟩ := h2P
    have hab : a ≠ b := hab_lt.ne
    have hcd : c ≠ d := hcd_lt.ne
    have hdist_abcd : ([a, b, c, d] : List α).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hab, hca.symm, hda.symm⟩, ⟨hcb.symm, hdb.symm⟩, hcd⟩
    have hdist_bacd : ([b, a, c, d] : List α).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hab.symm, hcb.symm, hdb.symm⟩, ⟨hca.symm, hda.symm⟩, hcd⟩
    have hdist_cdab : ([c, d, a, b] : List α).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hcd, hca, hcb⟩, ⟨hda, hdb⟩, hab⟩
    have hdist_dcab : ([d, c, a, b] : List α).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hcd.symm, hda, hdb⟩, ⟨hca, hcb⟩, hab⟩
    -- Check for a 3rd 2-clause → promote to `.three`.
    cases h3rd : findPair F.vars fun u v ↦
        decide (u < v ∧ {u, v} ∈ F.clauses ∧ ({u, v} : Finset α) ≠ {a, b} ∧
          ({u, v} : Finset α) ≠ {c, d}) with
    | some uv =>
      obtain ⟨u, v⟩ := uv
      simp only [Option.isSome_some, ↓reduceIte, branchActionSpec_promote_iff]
      obtain ⟨-, -, h3P⟩ := findPair_eq_some h3rd
      simp only [decide_eq_true_eq] at h3P
      refine ⟨by decide, inFamily_three_iff.mpr ⟨?_, hnp⟩, phiBound_three_le_twoD _ _⟩
      rw [hasType_three_iff]
      refine ⟨{a, b}, mem_twoClauses.mpr ⟨habF, card_pair hab⟩,
        {c, d}, mem_twoClauses.mpr ⟨hcdF, card_pair hcd⟩,
        {u, v}, mem_twoClauses.mpr ⟨h3P.2.1, card_pair h3P.1.ne⟩,
        ?_, h3P.2.2.1.symm, h3P.2.2.2.symm, ?_⟩
      · intro h; have : c ∈ ({a, b} : Finset α) := h ▸ (by simp); simp [hca, hcb] at this
      · intro x ⟨hx1, hx2, _⟩
        simp only [mem_insert, mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
          first | exact hca rfl | exact hda rfl | exact hcb rfl | exact hdb rfl
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have honly2 : ∀ C ∈ F.clauses, C ≠ {a, b} → C ≠ {c, d} → C.card = 3 := by
        intro C hCF hne1 hne2
        have hle := hk.card_le hCF
        have hge := hge2 C hCF
        by_contra hne3
        have hc2 : C.card = 2 := by omega
        obtain ⟨u, v, -, huv, rfl⟩ := twoElems_of_card_two hc2
        have hf := findPair_eq_none h3rd (F.clauses_subset _ hCF (by simp : u ∈ _))
          (F.clauses_subset _ hCF (by simp : v ∈ _))
        simp [huv, hCF, hne1, hne2] at hf
      have honly2_ba : ∀ C ∈ F.clauses, C ≠ {b, a} → C ≠ {c, d} → C.card = 3 := fun C hC h1' h2' ↦
        honly2 C hC (by rwa [pair_comm]) h2'
      have honly2_cd : ∀ C ∈ F.clauses, C ≠ {c, d} → C ≠ {a, b} → C.card = 3 := fun C hC h1' h2' ↦
        honly2 C hC h2' h1'
      have honly2_dc : ∀ C ∈ F.clauses, C ≠ {d, c} → C ≠ {a, b} → C.card = 3 := fun C hC h1' h2' ↦
        honly2 C hC h2' (by rwa [pair_comm])
      -- P(2d, 1)
      by_cases hda3 : 3 ≤ F.deg a
      · simp only [hda3, ↓reduceIte]
        exact branchPhi2d_deg3_spec hk hclut hnp hdist_abcd habF hcdF honly2 hda3
      by_cases hdb3 : 3 ≤ F.deg b
      · simp only [hda3, hdb3, ↓reduceIte]
        exact branchPhi2d_deg3_spec hk hclut hnp hdist_bacd (pair_comm a b ▸ habF) hcdF
          honly2_ba hdb3
      by_cases hdc3 : 3 ≤ F.deg c
      · simp only [hda3, hdb3, hdc3, ↓reduceIte]
        exact branchPhi2d_deg3_spec hk hclut hnp hdist_cdab hcdF habF honly2_cd hdc3
      by_cases hdd3 : 3 ≤ F.deg d
      · simp only [hda3, hdb3, hdc3, hdd3, ↓reduceIte]
        exact branchPhi2d_deg3_spec hk hclut hnp hdist_dcab (pair_comm c d ▸ hcdF) habF
          honly2_dc hdd3
      simp only [hda3, hdb3, hdc3, hdd3, ↓reduceIte]
      have hda_le2 : F.deg a ≤ 2 := by omega
      have hdb_le2 : F.deg b ≤ 2 := by omega
      have hdc_le2 : F.deg c ≤ 2 := by omega
      have hdd_le2 : F.deg d ≤ 2 := by omega
      -- P(2d, 2): helper for any cross-clause `{x, y, e}`
      have hp2_helper : ∀ (x y z w : α) (C : Finset α),
          ([x, y, z, w] : List α).Nodup → {x, y} ∈ F.clauses → {z, w} ∈ F.clauses →
          (∀ D ∈ F.clauses, D ≠ {x, y} → D ≠ {z, w} → D.card = 3) →
          C ∈ F.clauses → x ∈ C → z ∈ C →
          BranchSpec F .twoD t [⟨{x}, ∅, .one⟩, ⟨{y}, {x}, .twoO⟩] := by
        intro x y z w C hd4 hxyF hzwF honly hCF hxC hzC
        have hd4' := hd4
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hd4'
        obtain ⟨⟨hxy, hxz, hxw⟩, ⟨hyz, hyw⟩, hzw⟩ := hd4'
        have hC_ne1 : C ≠ {x, y} := fun h ↦ by
          have : z ∈ ({x, y} : Finset α) := h ▸ hzC; simp [hxz.symm, hyz.symm] at this
        have hC_ne2 : C ≠ {z, w} := fun h ↦ by
          have : x ∈ ({z, w} : Finset α) := h ▸ hxC; simp [hxz, hxw] at this
        have hC3 : C.card = 3 := honly C hCF hC_ne1 hC_ne2
        have hyC : y ∉ C := notMem_of_clutter_pair hclut hxyF hCF hC_ne1 hxC
        have hwC : w ∉ C := notMem_of_clutter_pair hclut hzwF hCF hC_ne2 hzC
        have hcard1 : ((C.erase x).erase z).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hxz.symm, hzC⟩), card_erase_of_mem hxC, hC3]
        obtain ⟨e, he_set⟩ := card_eq_one.mp hcard1
        have hemem : e ∈ (C.erase x).erase z := he_set ▸ mem_singleton_self e
        have hez : e ≠ z := (mem_erase.mp hemem).1
        have hex : e ≠ x := (mem_erase.mp (mem_erase.mp hemem).2).1
        have heC : e ∈ C := (mem_erase.mp (mem_erase.mp hemem).2).2
        have hey : e ≠ y := fun h ↦ hyC (h ▸ heC)
        have hew : e ≠ w := fun h ↦ hwC (h ▸ heC)
        have hCeq : C = {x, z, e} := by
          rw [← insert_erase hxC, ← insert_erase (mem_erase.mpr ⟨hxz.symm, hzC⟩), he_set]
        have hd5 : ([x, y, z, w, e] : List α).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hxy, hxz, hxw, hex.symm⟩, ⟨hyz, hyw, hey.symm⟩, ⟨hzw, hez.symm⟩, hew.symm⟩
        exact branchSpec_phi2d_2 hnp hd5 hxyF hzwF (hCeq ▸ hCF)
      cases h2ac : findClause F fun C ↦ decide (a ∈ C ∧ c ∈ C) with
      | some C =>
        simp only [Option.isSome_some, ↓reduceIte, branchActionSpec_branch_iff]
        obtain ⟨hCF, hCP⟩ := findClause_eq_some h2ac
        simp only [decide_eq_true_eq] at hCP
        exact hp2_helper a b c d C hdist_abcd habF hcdF honly2 hCF hCP.1 hCP.2
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        cases h2ad : findClause F fun C ↦ decide (a ∈ C ∧ d ∈ C) with
        | some C =>
          simp only [Option.isSome_some, ↓reduceIte, branchActionSpec_branch_iff]
          obtain ⟨hCF, hCP⟩ := findClause_eq_some h2ad
          simp only [decide_eq_true_eq] at hCP
          have hdist' : ([a, b, d, c] : List α).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨hab, hda.symm, hca.symm⟩, ⟨hdb.symm, hcb.symm⟩, hcd.symm⟩
          exact hp2_helper a b d c C hdist' habF (pair_comm c d ▸ hcdF)
            (fun D hD h1' h2' ↦ honly2 D hD h1' (by rwa [pair_comm])) hCF hCP.1 hCP.2
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          cases h2bc : findClause F fun C ↦ decide (b ∈ C ∧ c ∈ C) with
          | some C =>
            simp only [Option.isSome_some, ↓reduceIte, branchActionSpec_branch_iff]
            obtain ⟨hCF, hCP⟩ := findClause_eq_some h2bc
            simp only [decide_eq_true_eq] at hCP
            exact hp2_helper b a c d C hdist_bacd (pair_comm a b ▸ habF) hcdF
              honly2_ba hCF hCP.1 hCP.2
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            cases h2bd : findClause F fun C ↦ decide (b ∈ C ∧ d ∈ C) with
            | some C =>
              simp only [Option.isSome_some, ↓reduceIte, branchActionSpec_branch_iff]
              obtain ⟨hCF, hCP⟩ := findClause_eq_some h2bd
              simp only [decide_eq_true_eq] at hCP
              have hdist' : ([b, a, d, c] : List α).Nodup := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, not_false_eq_true, and_true]
                exact ⟨⟨hab.symm, hdb.symm, hcb.symm⟩, ⟨hda.symm, hca.symm⟩, hcd.symm⟩
              exact hp2_helper b a d c C hdist' (pair_comm a b ▸ habF) (pair_comm c d ▸ hcdF)
                (fun D hD h1' h2' ↦ honly2 D hD (by rwa [pair_comm]) (by rwa [pair_comm]))
                hCF hCP.1 hCP.2
            | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              -- P(2d, 4): degree 1 check
              by_cases hda1 : F.deg a = 1
              · simp only [hda1, ↓reduceIte, branchActionSpec_branch_iff]
                exact branchSpec_phi2d_4 ht hdist_abcd habF hcdF hda1.le
              by_cases hdb1 : F.deg b = 1
              · simp only [hda1, hdb1, ↓reduceIte, branchActionSpec_branch_iff]
                exact branchSpec_phi2d_4 ht hdist_bacd (pair_comm a b ▸ habF) hcdF hdb1.le
              by_cases hdc1 : F.deg c = 1
              · simp only [hda1, hdb1, hdc1, ↓reduceIte, branchActionSpec_branch_iff]
                exact branchSpec_phi2d_4 ht hdist_cdab hcdF habF hdc1.le
              by_cases hdd1 : F.deg d = 1
              · simp only [hda1, hdb1, hdc1, hdd1, ↓reduceIte, branchActionSpec_branch_iff]
                exact branchSpec_phi2d_4 ht hdist_dcab (pair_comm c d ▸ hcdF) habF hdd1.le
              simp only [hda1, hdb1, hdc1, hdd1, ↓reduceIte]
              -- All four have degree exactly `2`!
              have hdeg2_of : ∀ (v : α) (C₀ : Finset α), C₀ ∈ F.clauses → v ∈ C₀ →
                  F.deg v ≤ 2 → F.deg v ≠ 1 →
                  ∃ S ∈ F.clauses,
                    findClause F (fun C ↦ decide (v ∈ C ∧ C ≠ C₀)) = some S ∧ v ∈ S ∧ S ≠ C₀ := by
                intro v C₀ hC₀ hvC₀ hle2 hne1
                have hge1 : 1 ≤ F.deg v := by
                  rw [deg_eq]; exact card_pos.mpr ⟨C₀, mem_filter.mpr ⟨hC₀, hvC₀⟩⟩
                cases hfC : findClause F fun C ↦ decide (v ∈ C ∧ C ≠ C₀) with
                | some S =>
                  obtain ⟨hSF, hSP⟩ := findClause_eq_some hfC
                  simp only [decide_eq_true_eq] at hSP
                  exact ⟨S, hSF, rfl, hSP.1, hSP.2⟩
                | none =>
                  exfalso
                  have hgt : 1 < (F.clauses.filter fun C ↦ v ∈ C).card := by rw [← deg_eq]; omega
                  obtain ⟨S, hS, hSne⟩ := Finset.exists_mem_ne hgt C₀
                  have hf' := findClause_eq_none hk hfC (mem_filter.mp hS).1
                  simp [(mem_filter.mp hS).2, hSne] at hf'
              obtain ⟨Ca, hCaF, hCa_eq, haCa, hCa_ne⟩ :=
                hdeg2_of a {a, b} habF (by simp) hda_le2 hda1
              obtain ⟨Cb, hCbF, hCb_eq, hbCb, hCb_ne⟩ :=
                hdeg2_of b {a, b} habF (by simp) hdb_le2 hdb1
              obtain ⟨Cc, hCcF, hCc_eq, hcCc, hCc_ne⟩ :=
                hdeg2_of c {c, d} hcdF (by simp) hdc_le2 hdc1
              obtain ⟨Cd, hCdF, hCd_eq, hdCd, hCd_ne⟩ :=
                hdeg2_of d {c, d} hcdF (by simp) hdd_le2 hdd1
              simp only [hCa_eq, hCb_eq, hCc_eq, hCd_eq]
              have hno_cross : ∀ C ∈ F.clauses,
                  (a ∈ C → c ∉ C ∧ d ∉ C) ∧ (b ∈ C → c ∉ C ∧ d ∉ C) := by
                intro C hCF
                refine ⟨fun haC ↦ ⟨fun hcC ↦ ?_, fun hdC ↦ ?_⟩,
                  fun hbC ↦ ⟨fun hcC ↦ ?_, fun hdC ↦ ?_⟩⟩
                · have := findClause_eq_none hk h2ac hCF; simp [haC, hcC] at this
                · have := findClause_eq_none hk h2ad hCF; simp [haC, hdC] at this
                · have := findClause_eq_none hk h2bc hCF; simp [hbC, hcC] at this
                · have := findClause_eq_none hk h2bd hCF; simp [hbC, hdC] at this
              have hdisj_Pa : Disjoint (Ca.erase a) {a, b, c, d} := by
                have hbCa := notMem_of_clutter_pair hclut habF hCaF hCa_ne haCa
                obtain ⟨hcCa, hdCa⟩ := (hno_cross Ca hCaF).1 haCa
                rw [Finset.disjoint_left]; intro z hz1 hz2
                rw [mem_erase] at hz1
                simp only [mem_insert, mem_singleton] at hz2
                rcases hz2 with rfl | rfl | rfl | rfl
                · exact hz1.1 rfl
                · exact hbCa hz1.2
                · exact hcCa hz1.2
                · exact hdCa hz1.2
              have hdisj_Pb : Disjoint (Cb.erase b) {a, b, c, d} := by
                have haCb := notMem_of_clutter_pair hclut (pair_comm a b ▸ habF) hCbF
                  (by rwa [pair_comm]) hbCb
                obtain ⟨hcCb, hdCb⟩ := (hno_cross Cb hCbF).2 hbCb
                rw [Finset.disjoint_left]; intro z hz1 hz2
                rw [mem_erase] at hz1
                simp only [mem_insert, mem_singleton] at hz2
                rcases hz2 with rfl | rfl | rfl | rfl
                · exact haCb hz1.2
                · exact hz1.1 rfl
                · exact hcCb hz1.2
                · exact hdCb hz1.2
              have hdisj_Pc : Disjoint (Cc.erase c) {a, b, c, d} := by
                have hdCc := notMem_of_clutter_pair hclut hcdF hCcF hCc_ne hcCc
                rw [Finset.disjoint_left]; intro z hz1 hz2
                rw [mem_erase] at hz1
                simp only [mem_insert, mem_singleton] at hz2
                rcases hz2 with rfl | rfl | rfl | rfl
                · exact ((hno_cross Cc hCcF).1 hz1.2).1 hcCc
                · exact ((hno_cross Cc hCcF).2 hz1.2).1 hcCc
                · exact hz1.1 rfl
                · exact hdCc hz1.2
              have hdisj_Pd : Disjoint (Cd.erase d) {a, b, c, d} := by
                have hcCd := notMem_of_clutter_pair hclut (pair_comm c d ▸ hcdF) hCdF
                  (by rwa [pair_comm]) hdCd
                rw [Finset.disjoint_left]; intro z hz1 hz2
                rw [mem_erase] at hz1
                simp only [mem_insert, mem_singleton] at hz2
                rcases hz2 with rfl | rfl | rfl | rfl
                · exact ((hno_cross Cd hCdF).1 hz1.2).2 hdCd
                · exact ((hno_cross Cd hCdF).2 hz1.2).2 hdCd
                · exact hcCd hz1.2
                · exact hz1.1 rfl
              have hCa3 : Ca.card = 3 := honly2 Ca hCaF hCa_ne fun h ↦
                ((hno_cross Ca hCaF).1 haCa).1 (h ▸ by simp)
              have hCb3 : Cb.card = 3 := honly2 Cb hCbF hCb_ne fun h ↦
                ((hno_cross Cb hCbF).2 hbCb).1 (h ▸ by simp)
              have hCc3 : Cc.card = 3 := honly2 Cc hCcF (fun h ↦
                ((hno_cross Cc hCcF).1 (h ▸ by simp)).1 hcCc) hCc_ne
              have hCd3 : Cd.card = 3 := honly2 Cd hCdF (fun h ↦
                ((hno_cross Cd hCdF).1 (h ▸ by simp)).2 hdCd) hCd_ne
              have hPa2 : (Ca.erase a).card = 2 := by rw [card_erase_of_mem haCa, hCa3]
              have hPb2 : (Cb.erase b).card = 2 := by rw [card_erase_of_mem hbCb, hCb3]
              have hPc2 : (Cc.erase c).card = 2 := by rw [card_erase_of_mem hcCc, hCc3]
              -- Helper for P(2d, 3a) across pairs
              have hp3a_helper : ∀ (x y z w : α) (Cx Cz : Finset α),
                  ([x, y, z, w] : List α).Nodup → {x, y} ∈ F.clauses → {z, w} ∈ F.clauses →
                  Cx ∈ F.clauses → Cz ∈ F.clauses → x ∈ Cx → z ∈ Cz →
                  (Cx.erase x).card = 2 → Cx.erase x = Cz.erase z →
                  Disjoint (Cx.erase x) {a, b, c, d} →
                  ({x, y, z, w} : Finset α) = {a, b, c, d} →
                  F.deg x ≤ 2 → F.deg z ≤ 2 →
                  BranchSpec F .twoD t
                    [⟨{x, w}, {y, z}, .one⟩, ⟨{y, z}, {x, w}, .one⟩,
                     ⟨{y, w}, {x, z}, .one⟩, ⟨{x, z}, ∅, .zero⟩] := by
                intro x y z w Cx Cz hd4 hxyF hzwF hCxF hCzF hxCx hzCz hcardP hPeq hPdisj hset
                  hdx hdz
                obtain ⟨e, f, hef, hPef⟩ := card_eq_two.mp hcardP
                have hCx_eq : Cx = {x, e, f} := by rw [← insert_erase hxCx, hPef]
                have hCz_eq : Cz = {z, e, f} := by rw [← insert_erase hzCz, ← hPeq, hPef]
                have hdisj_ef : Disjoint ({e, f} : Finset α) {x, y, z, w} := by
                  rwa [hset, ← hPef]
                have hna : ∀ p ∈ ({e, f} : Finset α), ∀ q ∈ ({x, y, z, w} : Finset α), p ≠ q :=
                  fun p hp q hq h ↦ Finset.disjoint_left.mp hdisj_ef hp (h ▸ hq)
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hd4
                obtain ⟨⟨hxy, hxz, hxw⟩, ⟨hyz, hyw⟩, hzw⟩ := hd4
                have hd6 : ([x, y, z, w, e, f] : List α).Nodup := by
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, not_false_eq_true, and_true]
                  exact ⟨⟨hxy, hxz, hxw, (hna e (by simp) x (by simp)).symm,
                      (hna f (by simp) x (by simp)).symm⟩,
                    ⟨hyz, hyw, (hna e (by simp) y (by simp)).symm,
                      (hna f (by simp) y (by simp)).symm⟩,
                    ⟨hzw, (hna e (by simp) z (by simp)).symm,
                      (hna f (by simp) z (by simp)).symm⟩,
                    ⟨(hna e (by simp) w (by simp)).symm, (hna f (by simp) w (by simp)).symm⟩, hef⟩
                exact branchSpec_phi2d_3a ht hd6 hxyF hzwF (hCx_eq ▸ hCxF) (hCz_eq ▸ hCzF) hdx hdz
              -- Dispatch P(2d, 3a), P(2d, 3b/c), P(2d, 5)
              by_cases hacP : Ca.erase a = Cc.erase c
              · simp only [hacP, ↓reduceIte, branchActionSpec_branch_iff]
                exact hp3a_helper a b c d Ca Cc hdist_abcd habF hcdF hCaF hCcF haCa hcCc hPa2
                  hacP hdisj_Pa rfl hda_le2 hdc_le2
              simp only [hacP, ↓reduceIte]
              by_cases hadP : Ca.erase a = Cd.erase d
              · simp only [hadP, ↓reduceIte, branchActionSpec_branch_iff]
                have hdist' : ([a, b, d, c] : List α).Nodup := by
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, not_false_eq_true, and_true]
                  exact ⟨⟨hab, hda.symm, hca.symm⟩, ⟨hdb.symm, hcb.symm⟩, hcd.symm⟩
                exact hp3a_helper a b d c Ca Cd hdist' habF (pair_comm c d ▸ hcdF) hCaF hCdF
                  haCa hdCd hPa2 hadP hdisj_Pa (by ext x; simp [or_comm])
                  hda_le2 hdd_le2
              simp only [hadP, ↓reduceIte]
              by_cases hbcP : Cb.erase b = Cc.erase c
              · simp only [hbcP, ↓reduceIte, branchActionSpec_branch_iff]
                exact hp3a_helper b a c d Cb Cc hdist_bacd (pair_comm a b ▸ habF) hcdF hCbF hCcF
                  hbCb hcCc hPb2 hbcP hdisj_Pb (by ext x; simp [or_left_comm])
                  hdb_le2 hdc_le2
              simp only [hbcP, ↓reduceIte]
              by_cases hbdP : Cb.erase b = Cd.erase d
              · simp only [hbdP, ↓reduceIte, branchActionSpec_branch_iff]
                have hdist' : ([b, a, d, c] : List α).Nodup := by
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, not_false_eq_true, and_true]
                  exact ⟨⟨hab.symm, hdb.symm, hcb.symm⟩, ⟨hda.symm, hca.symm⟩, hcd.symm⟩
                exact hp3a_helper b a d c Cb Cd hdist' (pair_comm a b ▸ habF) (pair_comm c d ▸ hcdF)
                  hCbF hCdF hbCb hdCd hPb2 hbdP hdisj_Pb
                  (by ext x; simp [or_comm, or_left_comm])
                  hdb_le2 hdd_le2
              simp only [hbdP, ↓reduceIte]
              by_cases habP : Ca.erase a = Cb.erase b
              · simp only [habP, ↓reduceIte]
                obtain ⟨e, f, hef_eq, hef_lt, hPa_ef⟩ := twoElems_of_card_two hPa2
                simp only [← habP, hef_eq]
                have hCa_ef : Ca = {a, e, f} := by rw [← insert_erase haCa, hPa_ef]
                have hCb_ef : Cb = {b, e, f} := by rw [← insert_erase hbCb, ← habP, hPa_ef]
                have hna : ∀ p ∈ ({e, f} : Finset α), ∀ q ∈ ({a, b, c, d} : Finset α), p ≠ q :=
                  fun p hp q hq h ↦ Finset.disjoint_left.mp (hPa_ef ▸ hdisj_Pa) hp (h ▸ hq)
                have hd6 : ([a, b, c, d, e, f] : List α).Nodup := by
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, not_false_eq_true, and_true]
                  exact ⟨⟨hab, hca.symm, hda.symm, (hna e (by simp) a (by simp)).symm,
                      (hna f (by simp) a (by simp)).symm⟩,
                    ⟨hcb.symm, hdb.symm, (hna e (by simp) b (by simp)).symm,
                      (hna f (by simp) b (by simp)).symm⟩,
                    ⟨hcd, (hna e (by simp) c (by simp)).symm, (hna f (by simp) c (by simp)).symm⟩,
                    ⟨(hna e (by simp) d (by simp)).symm, (hna f (by simp) d (by simp)).symm⟩,
                    hef_lt.ne⟩
                exact branchPhi2d_samePair_spec hk hclut hnp ht hd6 habF hcdF
                  (hCa_ef ▸ hCaF) (hCb_ef ▸ hCbF) hda_le2 hdb_le2 honly2
              simp only [habP, ↓reduceIte]
              by_cases hcdP : Cc.erase c = Cd.erase d
              · simp only [hcdP, ↓reduceIte]
                obtain ⟨e, f, hef_eq, hef_lt, hPc_ef⟩ := twoElems_of_card_two hPc2
                simp only [← hcdP, hef_eq]
                have hCc_ef : Cc = {c, e, f} := by rw [← insert_erase hcCc, hPc_ef]
                have hCd_ef : Cd = {d, e, f} := by rw [← insert_erase hdCd, ← hcdP, hPc_ef]
                have hna : ∀ p ∈ ({e, f} : Finset α), ∀ q ∈ ({a, b, c, d} : Finset α), p ≠ q :=
                  fun p hp q hq h ↦ Finset.disjoint_left.mp (hPc_ef ▸ hdisj_Pc) hp (h ▸ hq)
                have hd6 : ([c, d, a, b, e, f] : List α).Nodup := by
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, not_false_eq_true, and_true]
                  exact ⟨⟨hcd, hca, hcb, (hna e (by simp) c (by simp)).symm,
                      (hna f (by simp) c (by simp)).symm⟩,
                    ⟨hda, hdb, (hna e (by simp) d (by simp)).symm,
                      (hna f (by simp) d (by simp)).symm⟩,
                    ⟨hab, (hna e (by simp) a (by simp)).symm, (hna f (by simp) a (by simp)).symm⟩,
                    ⟨(hna e (by simp) b (by simp)).symm, (hna f (by simp) b (by simp)).symm⟩,
                    hef_lt.ne⟩
                exact branchPhi2d_samePair_spec hk hclut hnp ht hd6 hcdF habF
                  (hCc_ef ▸ hCcF) (hCd_ef ▸ hCdF) hdc_le2 hdd_le2 honly2_cd
              · simp only [hcdP, ↓reduceIte]
                obtain ⟨e, f, hef_eq, hef_lt, hPa_ef⟩ := twoElems_of_card_two hPa2
                obtain ⟨g, h, hgh_eq, hgh_lt, hPb_gh⟩ := twoElems_of_card_two hPb2
                simp only [hef_eq, hgh_eq, branchActionSpec_branch_iff]
                have hCa_ef : Ca = {a, e, f} := by rw [← insert_erase haCa, hPa_ef]
                have hCb_gh : Cb = {b, g, h} := by rw [← insert_erase hbCb, hPb_gh]
                have hne_efgh : ({e, f} : Finset α) ≠ {g, h} := by
                  rw [← hPa_ef, ← hPb_gh]; exact habP
                have hdisj4 : Disjoint ({e, f, g, h} : Finset α) {a, b, c, d} := by
                  rw [Finset.disjoint_left]; intro z hz1 hz2
                  simp only [mem_insert, mem_singleton] at hz1
                  rcases hz1 with rfl | rfl | rfl | rfl
                  · exact Finset.disjoint_left.mp (hPa_ef ▸ hdisj_Pa) (by simp) hz2
                  · exact Finset.disjoint_left.mp (hPa_ef ▸ hdisj_Pa) (by simp) hz2
                  · exact Finset.disjoint_left.mp (hPb_gh ▸ hdisj_Pb) (by simp) hz2
                  · exact Finset.disjoint_left.mp (hPb_gh ▸ hdisj_Pb) (by simp) hz2
                exact branchSpec_phi2d_5 ht hnp hab hca.symm hda.symm hcb.symm hdb.symm hcd
                  hef_lt.ne hgh_lt.ne hne_efgh hdisj4 habF hcdF
                  (hCa_ef ▸ hCaF) (hCb_gh ▸ hCbF) hda_le2 hdb_le2

end Papers.arxiv_2601_04072
