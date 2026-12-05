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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Case Lemmas for Formula Type `2d` (`Φ_{2d}`)

This module formalizes the complete computable branching/promotion selector and soundness proof
for monotone 3-CNFs with two disjoint 2-clauses (`UpperBounds/twodisjoint/phi2d.tex`, cases
`P(2d, 1)` through `P(2d, 5)`).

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

/-! ### Private Helpers -/

/-- In a clutter, any clause distinct from `{x, y}` containing `x` cannot contain `y`. -/
theorem notMem_of_clutter_pair [DecidableEq α] {F : MonotoneCNF α}
    (hclut : F.IsClutter) {x y : α} {C : Finset α}
    (hxyF : {x, y} ∈ F.clauses) (hCF : C ∈ F.clauses) (hne : C ≠ {x, y}) (hxC : x ∈ C) :
    y ∉ C := by
  intro hyC
  have hsub : ({x, y} : Finset α) ⊆ C := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  exact hne ((isClutter_iff.mp hclut) {x, y} hxyF C hCF hsub).symm

private theorem eq_of_deg_one [DecidableEq α] {F : MonotoneCNF α} {x : α} {C₀ C : Finset α}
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

/-- If `F.deg x ≤ 2` and `C₁ ≠ C₂` both contain `x`, every clause containing `x` is `C₁` or `C₂`. -/
theorem mem_two_of_deg_two [DecidableEq α] {F : MonotoneCNF α} {x : α}
    {C₁ C₂ C : Finset α} (hdeg : F.deg x ≤ 2)
    (hC₁ : C₁ ∈ F.clauses) (hx₁ : x ∈ C₁)
    (hC₂ : C₂ ∈ F.clauses) (hx₂ : x ∈ C₂) (hne : C₁ ≠ C₂)
    (hC : C ∈ F.clauses) (hx : x ∈ C) : C = C₁ ∨ C = C₂ := by
  by_contra hnot
  push Not at hnot
  have hsub : ({C₁, C₂, C} : Finset (Finset α)) ⊆ F.clauses.filter fun D ↦ x ∈ D := by
    intro D hD; simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hC₁, hx₁⟩
    · exact mem_filter.mpr ⟨hC₂, hx₂⟩
    · exact mem_filter.mpr ⟨hC, hx⟩
  have h3 := card_le_card hsub
  rw [card_insert_of_notMem, card_pair hnot.2.symm, ← deg_eq] at h3
  · omega
  · simp [hne, hnot.1.symm]

private theorem sdiff_eq_self_of_disj [DecidableEq α] {C neg : Finset α} (h : Disjoint C neg) :
    C \ neg = C :=
  sdiff_eq_self_of_disjoint h

private theorem pair_sdiff_single [DecidableEq α] {a x y : α} {neg : Finset α}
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

/-- Helper: given two distinct 2-clauses `{x, y}` and `{u, v}` in `F.restrict pos neg`, pick
childType `.twoO` if they overlap or `.twoD` if disjoint, and prove `ValidBranch`. -/
@[expose] def typeTwoChoice [DecidableEq α] (D₁ D₂ : Finset α) : FormulaType :=
  if Disjoint D₁ D₂ then .twoD else .twoO

/-- `typeTwoChoice D₁ D₂ = .twoD` when `D₁` and `D₂` are disjoint. -/
theorem typeTwoChoice_eq_twoD [DecidableEq α] {D₁ D₂ : Finset α} (h : Disjoint D₁ D₂) :
    typeTwoChoice D₁ D₂ = .twoD := by
  simp [typeTwoChoice, h]

/-- `typeTwoChoice D₁ D₂ = .twoO` when `D₁` and `D₂` are not disjoint. -/
theorem typeTwoChoice_eq_twoO [DecidableEq α] {D₁ D₂ : Finset α} (h : ¬ Disjoint D₁ D₂) :
    typeTwoChoice D₁ D₂ = .twoO := by
  simp [typeTwoChoice, h]

/-- `typeTwoChoice D₁ D₂` is always either `.twoD` or `.twoO`. -/
theorem typeTwoChoice_mem [DecidableEq α] (D₁ D₂ : Finset α) :
    typeTwoChoice D₁ D₂ = .twoD ∨ typeTwoChoice D₁ D₂ = .twoO := by
  unfold typeTwoChoice; split_ifs <;> simp

/-- `phiRatio` with child type `typeTwoChoice D₁ D₂` is at most that with `.twoD`. -/
theorem phiRatio_typeTwoChoice_le_twoD [DecidableEq α] (D₁ D₂ : Finset α) (i : FormulaType)
    (ds dt : ℤ) (isEven : Bool) :
    phiRatio (typeTwoChoice D₁ D₂) i ds dt isEven ≤ phiRatio .twoD i ds dt isEven := by
  rcases typeTwoChoice_mem D₁ D₂ with h | h
  · rw [h]
  · rw [h]; exact phiRatio_twoO_le_twoD i ds dt isEven

/-- Valid-branch builder choosing `.twoD` or `.twoO` according to disjointness of two distinct
2-clauses in `F.restrict pos neg`. -/
theorem validBranch_typeTwoChoice [DecidableEq α] {F : MonotoneCNF α}
    {pos neg D₁ D₂ : Finset α}
    (hpos : pos ⊆ F.vars) (hneg : neg ⊆ F.vars) (hdisj : Disjoint pos neg)
    (hprog : 1 ≤ pos.card + neg.card) (hnp : F.NoPairInThree)
    (h₁ : D₁ ∈ (F.restrict pos neg).twoClauses) (h₂ : D₂ ∈ (F.restrict pos neg).twoClauses)
    (hne : D₁ ≠ D₂) :
    ValidBranch F ⟨pos, neg, typeTwoChoice D₁ D₂⟩ := by
  rw [validBranch_iff]
  refine ⟨hpos, hneg, hdisj, hprog, Or.inr ?_⟩
  unfold typeTwoChoice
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

private theorem disjoint_pairs_of_ne [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint ({a, b} : Finset α) {c, d} := by
  rw [Finset.disjoint_left]; intro z hz1 hz2
  simp only [mem_insert, mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> contradiction

private theorem disjoint_pair_of_notMem [DecidableEq α] {γ : Finset α} {x y : α}
    (hx : x ∉ γ) (hy : y ∉ γ) : Disjoint ({x, y} : Finset α) γ := by
  rw [Finset.disjoint_left]; intro z hz1 hz2
  simp only [mem_insert, mem_singleton] at hz1
  rcases hz1 with rfl | rfl <;> contradiction

private theorem pair_subset_of_mem [DecidableEq α] {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) : ({x, y} : Finset α) ⊆ s := by
  intro z hz; simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

private theorem validBranch_one_of_disj_pairs [DecidableEq α] {F : MonotoneCNF α}
    {x y u v c d : α} (hx : x ∈ F.vars) (hy : y ∈ F.vars) (hu : u ∈ F.vars) (hv : v ∈ F.vars)
    (hdisj_uv : Disjoint ({x, y} : Finset α) {u, v})
    (hcd : c ≠ d) (hcdF : {c, d} ∈ F.clauses)
    (hdisj_xy : Disjoint ({c, d} : Finset α) {x, y})
    (hdisj_cd_uv : Disjoint ({c, d} : Finset α) {u, v}) :
    ValidBranch F ⟨{x, y}, {u, v}, .one⟩ :=
  validBranch_one_of_clause (pair_subset_of_mem hx hy) (pair_subset_of_mem hu hv) hdisj_uv
    (one_le_card_add_of_mem_left (mem_insert_self _ _)) hcdF hdisj_xy
    (by rw [sdiff_eq_self_of_disj hdisj_cd_uv, card_pair hcd])

private theorem nodup_six {a b c d e f : α} (hdist : ([a, b, c, d, e, f] : List α).Nodup) :
    ((a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) ∧
      (c ≠ d ∧ c ≠ e ∧ c ≠ f) ∧ (d ≠ e ∧ d ≠ f) ∧ e ≠ f) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  exact hdist

/-! ### Private Branch-Spec Builders for `P(2d, 1)` .. `P(2d, 5)` -/

/-- Case `P(2d, 1)`: `a` has degree `≥ 3`, with two outside 3-clauses `C₁, C₂` (`a ∈ C₁, C₂`,
`b ∉ C₁, C₂`, `{c, d} ⊄ C₁, C₂`). Handles both subcases (whether `C₁ \ {a}`, `C₂ \ {a}`, `{c, d}`
share a common vertex or not). -/
theorem branchSpec_phi2d_1a [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) {a b c d : α}
    (hdist : ([a, b, c, d] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses)
    {C₁ C₂ : Finset α} (hC₁ : C₁ ∈ F.clauses) (hC₂ : C₂ ∈ F.clauses)
    (hC₁3 : C₁.card = 3) (hC₂3 : C₂.card = 3) (h12 : C₁ ≠ C₂)
    (ha1 : a ∈ C₁) (ha2 : a ∈ C₂) (hb1 : b ∉ C₁) (hb2 : b ∉ C₂)
    (hcd1 : C₁ \ {a} ≠ {c, d}) (hcd2 : C₂ \ {a} ≠ {c, d})
    (hno : ∀ w : α, ¬ (w ∈ C₁ \ {a} ∧ w ∈ C₂ \ {a} ∧ w ∈ ({c, d} : Finset α))) :
    BranchSpec F .twoD t [⟨{a}, ∅, .one⟩, ⟨{b}, {a}, .three⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hdist
  obtain ⟨haV, hbV⟩ := F.pair_mem_vars habF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · refine validBranch_one_of_clause (by simp [haV]) (empty_subset _)
        (disjoint_empty_right _) (by simp) hcdF (by simp [hac, had]) ?_
      rw [sdiff_empty, card_pair hcd]
    · have h2c_cd : ({c, d} : Finset α) ∈ (F.restrict {b} {a}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨{c, d}, hcdF, by simp [hbc, hbd],
          sdiff_eq_self_of_disj (by simp [hac, had])⟩, card_pair hcd⟩
      have h2c_1 : C₁ \ {a} ∈ (F.restrict {b} {a}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨C₁, hC₁, disjoint_singleton_right.mpr hb1, rfl⟩, ?_⟩
        rw [sdiff_singleton_eq_erase, card_erase_of_mem ha1, hC₁3]
      have h2c_2 : C₂ \ {a} ∈ (F.restrict {b} {a}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨C₂, hC₂, disjoint_singleton_right.mpr hb2, rfl⟩, ?_⟩
        rw [sdiff_singleton_eq_erase, card_erase_of_mem ha2, hC₂3]
      have hne12 : C₁ \ {a} ≠ C₂ \ {a} := fun heq ↦ by
        rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase] at heq
        exact h12 (by rw [← insert_erase ha1, ← insert_erase ha2, heq])
      exact validBranch_three_of_clauses (by simp [hbV]) (by simp [haV])
        (disjoint_singleton.mpr hab.symm) (by simp) hnp h2c_1 h2c_2 h2c_cd hne12 hcd1 hcd2 hno
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .one⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      exact ⟨⟨{b}, {a}, .three⟩, by simp, singleton_subset_iff.mpr hbγ,
        disjoint_singleton_left.mpr haγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp <;> norm_num [phiRatio_true, phiRatio_false]

theorem branchSpec_phi2d_1b [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    {a b c d f h : α}
    (hdist : ([a, b, c, d, f, h] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses)
    (h1 : {a, d, f} ∈ F.clauses) (h2 : {a, d, h} ∈ F.clauses) :
    BranchSpec F .twoD t
      [⟨{a}, ∅, .one⟩, ⟨{b, c, f, h}, {a, d}, .zero⟩, ⟨{b, d}, {a}, .zero⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had, haf, hah⟩, ⟨hbc, hbd, hbf, hbh⟩, ⟨hcd, hcf, hch⟩,
    ⟨hdf, hdh⟩, hfh⟩ := hdist
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ hcdF (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ hcdF (by simp)
  have hfV : f ∈ F.vars := F.clauses_subset _ h1 (by simp)
  have hhV : h ∈ F.vars := F.clauses_subset _ h2 (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · refine validBranch_one_of_clause (by simp [haV]) (empty_subset _)
        (disjoint_empty_right _) (by simp) hcdF (by simp [hac, had]) ?_
      rw [sdiff_empty, card_pair hcd]
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl | rfl | rfl <;> rcases hx2 with rfl | rfl <;>
            contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _))
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        (by simp [haV]) (by simp [hab, had]) (one_le_card_add_of_mem_left (mem_insert_self _ _))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .one⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      by_cases hdγ : d ∈ γ
      · refine ⟨⟨{b, d}, {a}, .zero⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · have hcγ : c ∈ γ := hTr.mem_other_of_pair (pair_comm c d ▸ hcdF) hdγ
        have hfγ : f ∈ γ := hTr.mem_third_of_triple h1 haγ hdγ
        have hhγ : h ∈ γ := hTr.mem_third_of_triple h2 haγ hdγ
        refine ⟨⟨{b, c, f, h}, {a, d}, .zero⟩, by simp, ?_, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · exact disjoint_pair_of_notMem (by assumption) (by assumption)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_right (x := d) (by simp) (by simp)⟩
  · have h4 : ({b, c, f, h} : Finset α).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hfh]
      · simp [hcf, hch]
      · simp [hbc, hbf, hbh]
    have h2_ad : ({a, d} : Finset α).card = 2 := card_pair had
    have h2_bd : ({b, d} : Finset α).card = 2 := card_pair hbd
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h4, h2_ad, h2_bd] <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2d, 2)`: `{a, c, e}` joins `{a, b}` and `{c, d}` (`e ∉ {a, b, c, d}`). -/
theorem branchSpec_phi2d_2 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (hnp : F.NoPairInThree) {a b c d e : α}
    (hdist : ([a, b, c, d, e] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses) (hace : {a, c, e} ∈ F.clauses) :
    BranchSpec F .twoD t [⟨{a}, ∅, .one⟩, ⟨{b}, {a}, .twoO⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hdist
  obtain ⟨haV, hbV⟩ := F.pair_mem_vars habF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · refine validBranch_one_of_clause (by simp [haV]) (empty_subset _)
        (disjoint_empty_right _) (by simp) hcdF (by simp [hac, had]) ?_
      rw [sdiff_empty, card_pair hcd]
    · exact validBranch_twoO_of_clauses (by simp [hbV]) (by simp [haV])
        (disjoint_singleton.mpr hab.symm) (by simp) hnp hcd hce hde
        hcdF (by simp [hbc, hbd]) (sdiff_eq_self_of_disj (by simp [hac, had]))
        hace (by simp [hab.symm, hbc, hbe])
        (pair_sdiff_single (by simp) (by simp [hac.symm]) (by simp [hae.symm]))
  · intro γ hγ
    obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · exact ⟨⟨{a}, ∅, .one⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      exact ⟨⟨{b}, {a}, .twoO⟩, by simp, singleton_subset_iff.mpr hbγ,
        disjoint_singleton_left.mpr haγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2d, 4)`: `a` appears uniquely in `{a, b}` (alongside disjoint `{c, d}`). -/
theorem branchSpec_phi2d_4 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {a b c d : α}
    (hdist : ([a, b, c, d] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses) (hdega : F.deg a ≤ 1) :
    BranchSpec F .twoD t [⟨{a}, {b}, .one⟩, ⟨{b}, {a}, .one⟩] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hdist
  obtain ⟨haV, hbV⟩ := F.pair_mem_vars habF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · refine validBranch_one_of_clause (by simp [haV]) (by simp [hbV])
        (disjoint_singleton.mpr hab) (by simp) hcdF (by simp [hac, had]) ?_
      rw [sdiff_eq_self_of_disj (by simp [hbc, hbd]), card_pair hcd]
    · refine validBranch_one_of_clause (by simp [hbV]) (by simp [haV])
        (disjoint_singleton.mpr hab.symm) (by simp) hcdF (by simp [hbc, hbd]) ?_
      rw [sdiff_eq_self_of_disj (by simp [hac, had]), card_pair hcd]
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ
    · have hbγ : b ∉ γ := fun hbγ ↦ notMem_of_forall_mem_exists_other ht hγ (fun C hC haC ↦ by
        rw [eq_of_deg_one hdega habF (by simp) hC haC]; exact ⟨b, by simp, hab.symm, hbγ⟩) haγ
      exact ⟨⟨{a}, {b}, .one⟩, by simp, singleton_subset_iff.mpr haγ,
        disjoint_singleton_left.mpr hbγ⟩
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      exact ⟨⟨{b}, {a}, .one⟩, by simp, singleton_subset_iff.mpr hbγ,
        disjoint_singleton_left.mpr haγ⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
    exact Branch.exclusive_left (x := a) (by simp) (by simp)
  · cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2d, 3a)`: `{a, e, f}` and `{c, e, f}` share `{e, f}` across the two 2-clauses
`{a, b}` and `{c, d}`, with `deg a ≤ 2`, `deg c ≤ 2`. -/
theorem branchSpec_phi2d_3a [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {a b c d e f : α}
    (hdist : ([a, b, c, d, e, f] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses)
    (haef : {a, e, f} ∈ F.clauses) (hcef : {c, e, f} ∈ F.clauses)
    (hdega : F.deg a ≤ 2) (hdegc : F.deg c ≤ 2) :
    BranchSpec F .twoD t
      [⟨{a, d}, {b, c}, .one⟩, ⟨{b, c}, {a, d}, .one⟩,
       ⟨{b, d}, {a, c}, .one⟩, ⟨{a, c}, ∅, .zero⟩] := by
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
    ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := nodup_six hdist
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hcV : c ∈ F.vars := F.clauses_subset _ hcdF (by simp)
  have hdV : d ∈ F.vars := F.clauses_subset _ hcdF (by simp)
  have hne_a : ({a, b} : Finset α) ≠ {a, e, f} := fun h ↦ by
    have : b ∈ ({a, e, f} : Finset α) := h ▸ by simp
    simp [hab.symm, hbe, hbf] at this
  have hne_c : ({c, d} : Finset α) ≠ {c, e, f} := fun h ↦ by
    have : d ∈ ({c, e, f} : Finset α) := h ▸ by simp
    simp [hcd.symm, hde, hdf] at this
  have ha_only : ∀ C ∈ F.clauses, a ∈ C → C = {a, b} ∨ C = {a, e, f} := fun C hC haC ↦
    mem_two_of_deg_two hdega habF (by simp) haef (by simp) hne_a hC haC
  have hc_only : ∀ C ∈ F.clauses, c ∈ C → C = {c, d} ∨ C = {c, e, f} := fun C hC hcC ↦
    mem_two_of_deg_two hdegc hcdF (by simp) hcef (by simp) hne_c hC hcC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl
    · refine validBranch_one_of_clause
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hcef
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl <;>
            contradiction) ?_
      rw [pair_sdiff_single (by simp) (by simp [hbe.symm, hce.symm]) (by simp [hbf.symm, hcf.symm]),
        card_pair hef]
    · refine validBranch_one_of_clause
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) haef
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl <;>
            contradiction) ?_
      rw [pair_sdiff_single (by simp) (by simp [hae.symm, hde.symm]) (by simp [haf.symm, hdf.symm]),
        card_pair hef]
    · refine validBranch_one_of_clause
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) haef
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl <;>
            contradiction) ?_
      rw [pair_sdiff_single (by simp) (by simp [hae.symm, hce.symm]) (by simp [haf.symm, hcf.symm]),
        card_pair hef]
    · exact validBranch_zero
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption) (empty_subset _) (disjoint_empty_right _) (by simp)
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ <;> by_cases hcγ : c ∈ γ
    · refine ⟨⟨{a, c}, ∅, .zero⟩, by simp, ?_, disjoint_empty_left _⟩
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · have hdγ : d ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits hcdF
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
      have hefγ : e ∈ γ ∨ f ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits hcef
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl | rfl
        · exact (hcγ hxγ).elim
        · exact Or.inl hxγ
        · exact Or.inr hxγ
      have hbγ : b ∉ γ := notMem_of_unique_critical_clause ht hγ haγ
        (fun C hC haC hne ↦ by
          rcases ha_only C hC haC with rfl | rfl
          · exact (hne rfl).elim
          · rcases hefγ with heγ | hfγ
            · exact ⟨e, by simp, hae.symm, heγ⟩
            · exact ⟨f, by simp, haf.symm, hfγ⟩)
        (by simp) hab.symm
      refine ⟨⟨{a, d}, {b, c}, .one⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      have hefγ : e ∈ γ ∨ f ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits haef
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl | rfl
        · exact (haγ hxγ).elim
        · exact Or.inl hxγ
        · exact Or.inr hxγ
      have hdγ : d ∉ γ := notMem_of_unique_critical_clause ht hγ hcγ
        (fun C hC hcC hne ↦ by
          rcases hc_only C hC hcC with rfl | rfl
          · exact (hne rfl).elim
          · rcases hefγ with heγ | hfγ
            · exact ⟨e, by simp, hce.symm, heγ⟩
            · exact ⟨f, by simp, hcf.symm, hfγ⟩)
        (by simp) hcd.symm
      refine ⟨⟨{b, c}, {a, d}, .one⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · have hbγ : b ∈ γ := hTr.mem_other_of_pair habF haγ
      have hdγ : d ∈ γ := by
        obtain ⟨x, hxγ, hxC⟩ := hTr.hits hcdF
        simp only [mem_insert, mem_singleton] at hxC
        rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
      refine ⟨⟨{b, d}, {a, c}, .one⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · exact disjoint_pair_of_notMem (by assumption) (by assumption)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_right (x := c) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := c) (by simp) (by simp),
        Branch.exclusive_right (x := a) (by simp) (by simp)⟩,
      Branch.exclusive_right (x := a) (by simp) (by simp)⟩
  · have h_ad : ({a, d} : Finset α).card = 2 := card_pair had
    have h_bc : ({b, c} : Finset α).card = 2 := card_pair hbc
    have h_bd : ({b, d} : Finset α).card = 2 := card_pair hbd
    have h_ac : ({a, c} : Finset α).card = 2 := card_pair hac
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h_ad, h_bc, h_bd, h_ac] <;> norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2d, 3b)`: `{a, e, f}` and `{b, e, f}`, with `deg a ≤ 2`, `deg b ≤ 2`, and
`deg e ≤ 2` (so `e` always appears with `f`). -/
theorem branchSpec_phi2d_3b [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {a b c d e f : α}
    (hdist : ([a, b, c, d, e, f] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses)
    (haef : {a, e, f} ∈ F.clauses) (hbef : {b, e, f} ∈ F.clauses)
    (hdega : F.deg a ≤ 2) (hdege : F.deg e ≤ 2) :
    BranchSpec F .twoD t
      [ ⟨{a, f}, {b, e}, .one⟩
      , ⟨{a, e}, {b, f}, .one⟩
      , ⟨{b, f}, {a, e}, .one⟩
      , ⟨{b, e}, {a, f}, .one⟩
      , ⟨{a, b}, {e, f}, .one⟩ ] := by
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
    ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := nodup_six hdist
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ haef (by simp)
  have hfV : f ∈ F.vars := F.clauses_subset _ haef (by simp)
  have hne_ab_ef : ({a, b} : Finset α) ≠ {a, e, f} := fun h ↦ by
    have : b ∈ ({a, e, f} : Finset α) := h ▸ by simp
    simp [hab.symm, hbe, hbf] at this
  have hne_abef : ({a, e, f} : Finset α) ≠ {b, e, f} := fun h ↦ by
    have : a ∈ ({b, e, f} : Finset α) := h ▸ by simp
    simp [hab, hae, haf] at this
  have ha_only : ∀ C ∈ F.clauses, a ∈ C → C = {a, b} ∨ C = {a, e, f} := fun C hC haC ↦
    mem_two_of_deg_two hdega habF (by simp) haef (by simp) hne_ab_ef hC haC
  have he_only : ∀ C ∈ F.clauses, e ∈ C → C = {a, e, f} ∨ C = {b, e, f} := fun C hC heC ↦
    mem_two_of_deg_two hdege haef (by simp) hbef (by simp) hne_abef hC heC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl | rfl <;>
      exact validBranch_one_of_disj_pairs (by assumption) (by assumption)
        (by assumption) (by assumption)
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
        hcd hcdF
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    have hnot_ef : ¬ (e ∈ γ ∧ f ∈ γ) := fun ⟨heγ, hfγ⟩ ↦
      notMem_of_forall_mem_exists_other ht hγ (fun C hC heC ↦ by
        rcases he_only C hC heC with rfl | rfl <;> exact ⟨f, by simp, hef.symm, hfγ⟩) heγ
    by_cases haγ : a ∈ γ <;> by_cases hbγ : b ∈ γ
    · have hcrit : ∀ C ∈ F.clauses, a ∈ C → C ≠ {a, e, f} → ∃ z ∈ C, z ≠ a ∧ z ∈ γ :=
        fun C hC haC hne ↦ by
          rcases ha_only C hC haC with rfl | rfl
          · exact ⟨b, by simp, hab.symm, hbγ⟩
          · exact (hne rfl).elim
      have heγ := notMem_of_unique_critical_clause ht hγ haγ hcrit
        (by simp) hae.symm
      have hfγ := notMem_of_unique_critical_clause ht hγ haγ hcrit
        (by simp) haf.symm
      refine ⟨⟨{a, b}, {e, f}, .one⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · by_cases heγ : e ∈ γ
      · have hfγ : f ∉ γ := fun hfγ ↦ hnot_ef ⟨heγ, hfγ⟩
        refine ⟨⟨{a, e}, {b, f}, .one⟩, by simp, ?_, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact disjoint_pair_of_notMem (by assumption) (by assumption)
      · have hfγ : f ∈ γ := by
          obtain ⟨x, hxγ, hxC⟩ := hTr.hits hbef
          simp only [mem_insert, mem_singleton] at hxC
          rcases hxC with rfl | rfl | rfl <;> first | contradiction | exact hxγ
        refine ⟨⟨{a, f}, {b, e}, .one⟩, by simp, ?_, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · by_cases heγ : e ∈ γ
      · have hfγ : f ∉ γ := fun hfγ ↦ hnot_ef ⟨heγ, hfγ⟩
        refine ⟨⟨{b, e}, {a, f}, .one⟩, by simp, ?_, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact disjoint_pair_of_notMem (by assumption) (by assumption)
      · have hfγ : f ∈ γ := by
          obtain ⟨x, hxγ, hxC⟩ := hTr.hits haef
          simp only [mem_insert, mem_singleton] at hxC
          rcases hxC with rfl | rfl | rfl <;> first | contradiction | exact hxγ
        refine ⟨⟨{b, f}, {a, e}, .one⟩, by simp, ?_, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · exact (hbγ (hTr.mem_other_of_pair habF haγ)).elim
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := f) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := f) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := e) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := f) (by simp) (by simp),
        Branch.exclusive_left (x := f) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := e) (by simp) (by simp)⟩
  · have h_af : ({a, f} : Finset α).card = 2 := card_pair haf
    have h_be : ({b, e} : Finset α).card = 2 := card_pair hbe
    have h_ae : ({a, e} : Finset α).card = 2 := card_pair hae
    have h_bf : ({b, f} : Finset α).card = 2 := card_pair hbf
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_ef : ({e, f} : Finset α).card = 2 := card_pair hef
    cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h_af, h_be, h_ae, h_bf, h_ab, h_ef] <;>
      norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2d, 3c)`: `{a, e, f}` and `{b, e, f}`, with `deg a ≤ 2` and a 3rd 3-clause `Ce`
containing `e` (disjoint from `{a, b, f}`). -/
theorem branchSpec_phi2d_3c [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (hnp : F.NoPairInThree) (hclut : F.IsClutter) {a b c d e f : α}
    (hdist : ([a, b, c, d, e, f] : List α).Nodup)
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses)
    (haef : {a, e, f} ∈ F.clauses) (hbef : {b, e, f} ∈ F.clauses)
    (hdega : F.deg a ≤ 2)
    {Ce : Finset α} (hCe : Ce ∈ F.clauses) (hCe3 : Ce.card = 3)
    (heCe : e ∈ Ce) (haCe : a ∉ Ce) (hbCe : b ∉ Ce) (hfCe : f ∉ Ce) :
    let j := typeTwoChoice {c, d} (Ce.erase e)
    BranchSpec F .twoD t
      [ ⟨{a, e}, {b}, .one⟩
      , ⟨{a, f}, {b, e}, j⟩
      , ⟨{b, e}, {a}, .one⟩
      , ⟨{b, f}, {a, e}, j⟩
      , ⟨{a, b}, {e, f}, j⟩ ] := by
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
    ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := nodup_six hdist
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ haef (by simp)
  have hfV : f ∈ F.vars := F.clauses_subset _ haef (by simp)
  have hne_ab_ef : ({a, b} : Finset α) ≠ {a, e, f} := fun h ↦ by
    have : b ∈ ({a, e, f} : Finset α) := h ▸ by simp
    simp [hab.symm, hbe, hbf] at this
  have ha_only : ∀ C ∈ F.clauses, a ∈ C → C = {a, b} ∨ C = {a, e, f} := fun C hC haC ↦
    mem_two_of_deg_two hdega habF (by simp) haef (by simp) hne_ab_ef hC haC
  have hne_cd_Ce : ({c, d} : Finset α) ≠ Ce.erase e := fun heq ↦ by
    have hsub : ({c, d} : Finset α) ⊆ Ce := heq ▸ erase_subset e Ce
    have hEq := (isClutter_iff.mp hclut) {c, d} hcdF Ce hCe hsub
    have : e ∈ ({c, d} : Finset α) := hEq ▸ heCe
    simp [hce.symm, hde.symm] at this
  have hCe_card : (Ce.erase e).card = 2 := by rw [card_erase_of_mem heCe, hCe3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl | rfl | rfl
    · refine validBranch_one_of_clause
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption) (by simp [hbV]) (by simp [hab.symm, hbe])
            (one_le_card_add_of_mem_left (mem_insert_self _ _)) hcdF
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
        (by rw [sdiff_eq_self_of_disj (by simp [hbc, hbd]), card_pair hcd])
    · have h2cd : ({c, d} : Finset α) ∈ (F.restrict {a, f} {b, e}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨{c, d}, hcdF,
          (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [mem_insert, mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
              contradiction),
          sdiff_eq_self_of_disj (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [mem_insert, mem_singleton] at hx1 hx2;
            rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
              contradiction)⟩, card_pair hcd⟩
      have h2Ce : Ce.erase e ∈ (F.restrict {a, f} {b, e}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨Ce, hCe,
          (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [mem_insert, mem_singleton] at hx2
            rcases hx2 with rfl | rfl <;> contradiction),
          (by
            ext x; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
            exact ⟨fun ⟨hx, hnb, hne⟩ ↦ ⟨hne, hx⟩,
              fun ⟨hne, hx⟩ ↦ ⟨hx, fun h ↦ hbCe (h ▸ hx), hne⟩⟩)⟩, hCe_card⟩
      exact validBranch_typeTwoChoice
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hnp h2cd h2Ce hne_cd_Ce
    · refine validBranch_one_of_clause
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption) (by simp [haV]) (by simp [hab, hae])
            (one_le_card_add_of_mem_left (mem_insert_self _ _)) hcdF
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
        (by rw [sdiff_eq_self_of_disj (by simp [hac, had]), card_pair hcd])
    · have h2cd : ({c, d} : Finset α) ∈ (F.restrict {b, f} {a, e}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨{c, d}, hcdF,
          (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [mem_insert, mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
              contradiction),
          sdiff_eq_self_of_disj (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [mem_insert, mem_singleton] at hx1 hx2;
            rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
              contradiction)⟩, card_pair hcd⟩
      have h2Ce : Ce.erase e ∈ (F.restrict {b, f} {a, e}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨Ce, hCe,
          (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [mem_insert, mem_singleton] at hx2
            rcases hx2 with rfl | rfl <;> contradiction),
          (by
            ext x; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
            exact ⟨fun ⟨hx, hna, hne⟩ ↦ ⟨hne, hx⟩,
              fun ⟨hne, hx⟩ ↦ ⟨hx, fun h ↦ haCe (h ▸ hx), hne⟩⟩)⟩, hCe_card⟩
      exact validBranch_typeTwoChoice
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hnp h2cd h2Ce hne_cd_Ce
    · have h2cd : ({c, d} : Finset α) ∈ (F.restrict {a, b} {e, f}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨{c, d}, hcdF,
          (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [mem_insert, mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
              contradiction),
          sdiff_eq_self_of_disj (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [mem_insert, mem_singleton] at hx1 hx2;
            rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
              contradiction)⟩, card_pair hcd⟩
      have h2Ce : Ce.erase e ∈ (F.restrict {a, b} {e, f}).twoClauses := by
        rw [mem_twoClauses]
        refine ⟨mem_restrict_clauses.mpr ⟨Ce, hCe,
          (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [mem_insert, mem_singleton] at hx2
            rcases hx2 with rfl | rfl <;> contradiction),
          (by
            ext x; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
            exact ⟨fun ⟨hx, hne, hnf⟩ ↦ ⟨hne, hx⟩,
              fun ⟨hne, hx⟩ ↦ ⟨hx, hne, fun h ↦ hfCe (h ▸ hx)⟩⟩)⟩, hCe_card⟩
      exact validBranch_typeTwoChoice
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2;
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction)
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hnp h2cd h2Ce hne_cd_Ce
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ <;> by_cases hbγ : b ∈ γ
    · have hcrit : ∀ C ∈ F.clauses, a ∈ C → C ≠ {a, e, f} → ∃ z ∈ C, z ≠ a ∧ z ∈ γ :=
        fun C hC haC hne ↦ by
          rcases ha_only C hC haC with rfl | rfl
          · exact ⟨b, by simp, hab.symm, hbγ⟩
          · exact (hne rfl).elim
      have heγ := notMem_of_unique_critical_clause ht hγ haγ hcrit
        (by simp) hae.symm
      have hfγ := notMem_of_unique_critical_clause ht hγ haγ hcrit
        (by simp) haf.symm
      refine ⟨⟨{a, b}, {e, f}, typeTwoChoice {c, d} (Ce.erase e)⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · by_cases heγ : e ∈ γ
      · refine ⟨⟨{a, e}, {b}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr hbγ⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · have hfγ : f ∈ γ := by
          obtain ⟨x, hxγ, hxC⟩ := hTr.hits hbef
          simp only [mem_insert, mem_singleton] at hxC
          rcases hxC with rfl | rfl | rfl <;> first | contradiction | exact hxγ
        refine ⟨⟨{a, f}, {b, e}, typeTwoChoice {c, d} (Ce.erase e)⟩, by simp, ?_, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · by_cases heγ : e ∈ γ
      · refine ⟨⟨{b, e}, {a}, .one⟩, by simp, ?_, disjoint_singleton_left.mpr haγ⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · have hfγ : f ∈ γ := by
          obtain ⟨x, hxγ, hxC⟩ := hTr.hits haef
          simp only [mem_insert, mem_singleton] at hxC
          rcases hxC with rfl | rfl | rfl <;> first | contradiction | exact hxγ
        refine ⟨⟨{b, f}, {a, e}, typeTwoChoice {c, d} (Ce.erase e)⟩, by simp, ?_, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact disjoint_pair_of_notMem (by assumption) (by assumption)
    · exact (hbγ (hTr.mem_other_of_pair habF haγ)).elim
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := e) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := e) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_left (x := f) (by simp) (by simp)⟩,
      ⟨Branch.exclusive_left (x := e) (by simp) (by simp),
        Branch.exclusive_left (x := e) (by simp) (by simp)⟩,
      Branch.exclusive_left (x := f) (by simp) (by simp)⟩
  · have h_ae : ({a, e} : Finset α).card = 2 := card_pair hae
    have h_af : ({a, f} : Finset α).card = 2 := card_pair haf
    have h_be : ({b, e} : Finset α).card = 2 := card_pair hbe
    have h_bf : ({b, f} : Finset α).card = 2 := card_pair hbf
    have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    have h_ef : ({e, f} : Finset α).card = 2 := card_pair hef
    unfold typeTwoChoice
    split_ifs <;>
      cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
      simp [h_ae, h_af, h_be, h_bf, h_ab, h_ef] <;>
      norm_num [phiRatio_true, phiRatio_false]

/-- Case `P(2d, 5)`: `deg a ≤ 2`, `deg b ≤ 2`, `{a, e, f}` and `{b, g, h}` with
`{e, f} ≠ {g, h}` and `{e, f, g, h}` disjoint from `{a, b, c, d}`. -/
theorem branchSpec_phi2d_5 [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) (hnp : F.NoPairInThree) {a b c d e f g h : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hef : e ≠ f) (hgh : g ≠ h) (hne_efgh : ({e, f} : Finset α) ≠ {g, h})
    (hdisj4 : Disjoint ({e, f, g, h} : Finset α) {a, b, c, d})
    (habF : {a, b} ∈ F.clauses) (hcdF : {c, d} ∈ F.clauses)
    (haef : {a, e, f} ∈ F.clauses) (hbgh : {b, g, h} ∈ F.clauses)
    (hdega : F.deg a ≤ 2) (hdegb : F.deg b ≤ 2) :
    BranchSpec F .twoD t
      [⟨{a}, {b}, .twoD⟩, ⟨{b}, {a}, .twoD⟩, ⟨{a, b}, {e, f, g, h}, .one⟩] := by
  have hna : ∀ x ∈ ({e, f, g, h} : Finset α), ∀ y ∈ ({a, b, c, d} : Finset α), x ≠ y :=
    fun x hx y hy hxy ↦ Finset.disjoint_left.mp hdisj4 hx (hxy ▸ hy)
  have haV : a ∈ F.vars := F.clauses_subset _ habF (by simp)
  have hbV : b ∈ F.vars := F.clauses_subset _ habF (by simp)
  have heV : e ∈ F.vars := F.clauses_subset _ haef (by simp)
  have hfV : f ∈ F.vars := F.clauses_subset _ haef (by simp)
  have hgV : g ∈ F.vars := F.clauses_subset _ hbgh (by simp)
  have hhV : h ∈ F.vars := F.clauses_subset _ hbgh (by simp)
  have hne_a : ({a, b} : Finset α) ≠ {a, e, f} := fun h' ↦ by
    have : b ∈ ({a, e, f} : Finset α) := h' ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1 | h1
    · exact hab h1.symm
    · exact hna e (by simp) b (by simp) h1.symm
    · exact hna f (by simp) b (by simp) h1.symm
  have hne_b : ({a, b} : Finset α) ≠ {b, g, h} := fun h' ↦ by
    have : a ∈ ({b, g, h} : Finset α) := h' ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1 | h1
    · exact hab h1
    · exact hna g (by simp) a (by simp) h1.symm
    · exact hna h (by simp) a (by simp) h1.symm
  have ha_only : ∀ C ∈ F.clauses, a ∈ C → C = {a, b} ∨ C = {a, e, f} := fun C hC haC ↦
    mem_two_of_deg_two hdega habF (by simp) haef (by simp) hne_a hC haC
  have hb_only : ∀ C ∈ F.clauses, b ∈ C → C = {a, b} ∨ C = {b, g, h} := fun C hC hbC ↦
    mem_two_of_deg_two hdegb habF (by simp) hbgh (by simp) hne_b hC hbC
  have hcard34 : ({e, f, g, h} : Finset α).card = 3 ∨ ({e, f, g, h} : Finset α).card = 4 := by
    have hle4 : ({e, f, g, h} : Finset α).card ≤ 4 := by
      calc ({e, f, g, h} : Finset α).card
          ≤ ({f, g, h} : Finset α).card + 1 := card_insert_le _ _
        _ ≤ ({g, h} : Finset α).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
        _ = 4 := by rw [card_pair hgh]
    have hge3 : 3 ≤ ({e, f, g, h} : Finset α).card := by
      by_contra hlt
      have hsub1 : ({e, f} : Finset α) ⊆ {e, f, g, h} := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      have hsub2 : ({g, h} : Finset α) ⊆ {e, f, g, h} := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      have heq1 : ({e, f} : Finset α) = {e, f, g, h} :=
        eq_of_subset_of_card_le hsub1 (by rw [card_pair hef]; omega)
      have heq2 : ({g, h} : Finset α) = {e, f, g, h} :=
        eq_of_subset_of_card_le hsub2 (by rw [card_pair hgh]; omega)
      exact hne_efgh (heq1.trans heq2.symm)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro br hbr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl | rfl
    · exact validBranch_twoD_of_clauses (by simp [haV]) (by simp [hbV])
        (disjoint_singleton.mpr hab) (by simp) hnp hcd hgh
        (hna g (by simp) c (by simp)).symm (hna h (by simp) c (by simp)).symm
        (hna g (by simp) d (by simp)).symm (hna h (by simp) d (by simp)).symm
        hcdF (by simp [hac, had]) (sdiff_eq_self_of_disj (by simp [hbc, hbd]))
        hbgh (by simp [hab, (hna g (by simp) a (by simp)).symm, (hna h (by simp) a (by simp)).symm])
        (pair_sdiff_single (by simp) (by simp [hna g (by simp) b (by simp)])
          (by simp [hna h (by simp) b (by simp)]))
    · exact validBranch_twoD_of_clauses (by simp [hbV]) (by simp [haV])
        (disjoint_singleton.mpr hab.symm) (by simp) hnp hcd hef
        (hna e (by simp) c (by simp)).symm (hna f (by simp) c (by simp)).symm
        (hna e (by simp) d (by simp)).symm (hna f (by simp) d (by simp)).symm
        hcdF (by simp [hbc, hbd]) (sdiff_eq_self_of_disj (by simp [hac, had]))
        haef (by simp [hab.symm, (hna e (by simp) b (by simp)).symm,
          (hna f (by simp) b (by simp)).symm])
        (pair_sdiff_single (by simp) (by simp [hna e (by simp) a (by simp)])
          (by simp [hna f (by simp) a (by simp)]))
    · refine validBranch_one_of_clause
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption)
        (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact Finset.disjoint_left.mp hdisj4 hx2 (by
            simp only [mem_insert, mem_singleton] at hx1 ⊢
            rcases hx1 with rfl | rfl <;> simp))
        (one_le_card_add_of_mem_left (mem_insert_self _ _)) hcdF
        (disjoint_pairs_of_ne (by grind) (by grind) (by grind) (by grind))
        (by
          rw [sdiff_eq_self_of_disj (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            exact Finset.disjoint_left.mp hdisj4 hx2 (by
            simp only [mem_insert, mem_singleton] at hx1 ⊢
            rcases hx1 with rfl | rfl <;> simp)), card_pair hcd])
  · intro γ hγ
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    by_cases haγ : a ∈ γ <;> by_cases hbγ : b ∈ γ
    · have hcrit_a : ∀ C ∈ F.clauses, a ∈ C → C ≠ {a, e, f} → ∃ z ∈ C, z ≠ a ∧ z ∈ γ :=
        fun C hC haC hne ↦ by
          rcases ha_only C hC haC with rfl | rfl
          · exact ⟨b, by simp, hab.symm, hbγ⟩
          · exact (hne rfl).elim
      have hcrit_b : ∀ C ∈ F.clauses, b ∈ C → C ≠ {b, g, h} → ∃ z ∈ C, z ≠ b ∧ z ∈ γ :=
        fun C hC hbC hne ↦ by
          rcases hb_only C hC hbC with rfl | rfl
          · exact ⟨a, by simp, hab, haγ⟩
          · exact (hne rfl).elim
      have heγ := notMem_of_unique_critical_clause ht hγ haγ hcrit_a
        (by simp) (hna e (by simp) a (by simp))
      have hfγ := notMem_of_unique_critical_clause ht hγ haγ hcrit_a
        (by simp) (hna f (by simp) a (by simp))
      have hgγ := notMem_of_unique_critical_clause ht hγ hbγ hcrit_b
        (by simp) (hna g (by simp) b (by simp))
      have hhγ := notMem_of_unique_critical_clause ht hγ hbγ hcrit_b
        (by simp) (hna h (by simp) b (by simp))
      refine ⟨⟨{a, b}, {e, f, g, h}, .one⟩, by simp, ?_, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl | rfl <;> contradiction
    · exact ⟨⟨{a}, {b}, .twoD⟩, by simp, singleton_subset_iff.mpr haγ,
        disjoint_singleton_left.mpr hbγ⟩
    · exact ⟨⟨{b}, {a}, .twoD⟩, by simp, singleton_subset_iff.mpr hbγ,
        disjoint_singleton_left.mpr haγ⟩
    · exact (hbγ (hTr.mem_other_of_pair habF haγ)).elim
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
    refine ⟨⟨Branch.exclusive_left (x := a) (by simp) (by simp),
        Branch.exclusive_right (x := b) (by simp) (by simp)⟩,
      Branch.exclusive_right (x := a) (by simp) (by simp)⟩
  · have h_ab : ({a, b} : Finset α).card = 2 := card_pair hab
    rcases hcard34 with h3 | h4
    · cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
        simp [h_ab, h3] <;> norm_num [phiRatio_true, phiRatio_false]
    · cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
        simp [h_ab, h4] <;> norm_num [phiRatio_true, phiRatio_false]


end Papers.arxiv_2601_04072
