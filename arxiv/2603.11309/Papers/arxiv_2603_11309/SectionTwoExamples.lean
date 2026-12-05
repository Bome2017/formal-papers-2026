module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexa Gopaulsingh, "When are Two Subgroups
   Independent?", arXiv:2603.11309 (v2), https://arxiv.org/abs/2603.11309v2. Original paper
   copyright (c) 2026 Alexa Gopaulsingh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2603_11309.DihedralAndOrderExamples
public import Papers.arxiv_2603_11309.NormalityCriteria

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.IntervalCases

/-!
# Concrete Subgroup Independence Examples

Formalizes the concrete permutation-group examples `E1` (`Perm (Fin 3)`) and `mainEg`
(`Perm (Fin 4)`) from Section 2.2 of Alexa Gopaulsingh, *When are Two Subgroups Independent?*
(`arXiv:2603.11309v2`, `When_are_Two_Subgroups_Independent.tex`),
and publicly re-exports `Papers.arxiv_2603_11309.DihedralAndOrderExamples` (containing the
infinite dihedral example `\label{ZalansFavourite}`, the `Perm (Fin 3)` order-divisibility
example `\label{E2}`, and the unlabelled `Perm (Fin 4)` conjugacy-fusion example).

## Main declarations

- `Papers.arxiv_2603_11309.exE1A`, `Papers.arxiv_2603_11309.exE1B`,
  `Papers.arxiv_2603_11309.exE1_sup_eq_top`, `Papers.arxiv_2603_11309.exE1_inf_eq_bot`,
  `Papers.arxiv_2603_11309.exE1_not_isPairSeparatedInJoin`,
  `Papers.arxiv_2603_11309.exE1_not_isIndependent`: almost disjoint subgroups of `Perm (Fin 3)`
  that fail pair separation and independence.
- `Papers.arxiv_2603_11309.exMainEgA`, `Papers.arxiv_2603_11309.exMainEgB`,
  `Papers.arxiv_2603_11309.exMainEg_mem_sup_iff`,
  `Papers.arxiv_2603_11309.exMainEg_mem_normalClosure_A_iff`,
  `Papers.arxiv_2603_11309.exMainEg_mem_normalClosure_B_iff`,
  `Papers.arxiv_2603_11309.exMainEg_separated`,
  `Papers.arxiv_2603_11309.exMainEg_isIndependent`,
  `Papers.arxiv_2603_11309.exMainEg_not_normal_in_join`,
  `Papers.arxiv_2603_11309.exMainEg_normalClosures_nontrivial_inf`,
  `Papers.arxiv_2603_11309.exMainEg_noncommuting_order_dvd`: independent non-normal
  order-2 subgroups inside an 8-element dihedral subgroup of `Perm (Fin 4)`.
- Re-exported from `Papers.arxiv_2603_11309.DihedralAndOrderExamples`:
  `exDInfA`, `exDInfB`, `dInfParityHom`, `exDInf_sup_eq_top`, `exDInf_normalClosure_A_eq_ker`,
  `exDInf_normalClosure_B_eq_ker`, `exDInf_mem_normalClosure_A_iff`,
  `exDInf_mem_normalClosure_B_iff`, `exDInf_separated`, `exDInf_isIndependent`,
  `exDInf_not_normal_in_join`, `exE2A`, `exE2B`, `exE2_order_check`, `exE2_not_isIndependent`,
  `exConjA`, `exConjB`, `exConj_sup_eq_top`, `exConj_not_isConj_in_A`,
  `exConj_isConj_in_join`, `exConj_not_isIndependent`.

## Source correspondence

- `When_are_Two_Subgroups_Independent.tex`, Section 2.2:
  - Example `\label{E1}` (lines 265–268): `exE1A`, `exE1B`, `exE1_sup_eq_top`,
    `exE1_inf_eq_bot`, `exE1_not_isPairSeparatedInJoin`, `exE1_not_isIndependent`.
  - Example `\label{mainEg}` (lines 451–464) and Remark 1 calculation (line 517):
    `exMainEgGenA`, `exMainEgGenB`, `exMainEgA`, `exMainEgB`, `exMainEgJoinSet`,
    `exMainEg_mem_sup_iff`, `exMainEgNormalClosureASet`, `exMainEg_mem_normalClosure_A_iff`,
    `exMainEgNormalClosureBSet`, `exMainEg_mem_normalClosure_B_iff`, `exMainEg_separated`,
    `exMainEg_isIndependent`, `exMainEg_not_normal_in_join`,
    `exMainEg_normalClosures_nontrivial_inf`, `exMainEg_noncommuting_order_dvd`.
  - Example `\label{ZalansFavourite}` (lines 466–476), Example `\label{E2}` (lines 512–515), and
    the unlabelled conjugacy example (lines 578–581): moved to and re-exported from
    `Papers/arxiv_2603_11309/DihedralAndOrderExamples.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_11309

open Subgroup Equiv

section InternalHelpers

private theorem mem_zpowers_of_mul_self_eq_one {G : Type*} [Group G] {g x : G}
    (hg : g * g = 1) : x ∈ zpowers g ↔ x = 1 ∨ x = g := by
  have hnat : ∀ k : ℕ, g ^ k = 1 ∨ g ^ k = g := by
    intro k
    induction k with
    | zero => exact Or.inl (pow_zero g)
    | succ k ih =>
      rw [pow_succ]
      rcases ih with hk | hk
      · rw [hk, one_mul]
        exact Or.inr rfl
      · rw [hk, hg]
        exact Or.inl rfl
  constructor
  · rintro ⟨n, rfl⟩
    cases n with
    | ofNat k =>
      change g ^ (k : ℤ) = 1 ∨ g ^ (k : ℤ) = g
      rw [zpow_natCast]
      exact hnat k
    | negSucc k =>
      change g ^ Int.negSucc k = 1 ∨ g ^ Int.negSucc k = g
      rw [zpow_negSucc]
      rcases hnat (k + 1) with hk | hk
      · rw [hk, inv_one]
        exact Or.inl rfl
      · rw [hk, inv_eq_of_mul_eq_one_right hg]
        exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers x

private theorem end_zpowers_eq_one_or_id {G : Type*} [Group G] {g : G}
    (hg : g * g = 1) (α : zpowers g →* zpowers g) :
    α = 1 ∨ α = MonoidHom.id (zpowers g) := by
  let gen : zpowers g := ⟨g, mem_zpowers g⟩
  have hval : (α gen : G) = 1 ∨ (α gen : G) = g :=
    (mem_zpowers_of_mul_self_eq_one hg).mp (α gen).2
  rcases hval with h1 | hg'
  · left
    ext ⟨x, hx⟩
    rcases (mem_zpowers_of_mul_self_eq_one hg).mp hx with rfl | rfl
    · exact congrArg Subtype.val (map_one α)
    · exact h1
  · right
    ext ⟨x, hx⟩
    rcases (mem_zpowers_of_mul_self_eq_one hg).mp hx with rfl | rfl
    · exact congrArg Subtype.val (map_one α)
    · exact hg'

private def subgroupOfClosedFinset {G : Type*} [Group G] (S : Finset G)
    (h1 : (1 : G) ∈ S) (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (hinv : ∀ x ∈ S, x⁻¹ ∈ S) : Subgroup G where
  carrier := (S : Set G)
  mul_mem' hx hy := hmul _ hx _ hy
  one_mem' := h1
  inv_mem' hx := hinv _ hx

end InternalHelpers

/-! ### Transposition Pair in `Perm (Fin 3)` -/

section ExampleE1

/-- The subgroup of `Perm (Fin 3)` generated by the transposition `swap 0 1`. -/
def exE1A : Subgroup (Perm (Fin 3)) :=
  zpowers (swap (0 : Fin 3) 1)

/-- Explicit unfolding formula for `exE1A`. -/
theorem exE1A_def : exE1A = zpowers (swap (0 : Fin 3) 1) := by
  rfl

/-- The subgroup of `Perm (Fin 3)` generated by the transposition `swap 0 2`. -/
def exE1B : Subgroup (Perm (Fin 3)) :=
  zpowers (swap (0 : Fin 3) 2)

/-- Explicit unfolding formula for `exE1B`. -/
theorem exE1B_def : exE1B = zpowers (swap (0 : Fin 3) 2) := by
  rfl

/-- The subgroups `exE1A` and `exE1B` generate the full symmetric group `Perm (Fin 3)`. -/
theorem exE1_sup_eq_top : exE1A ⊔ exE1B = ⊤ := by
  rw [eq_top_iff]
  have ha : swap (0 : Fin 3) 1 ∈ exE1A ⊔ exE1B :=
    mem_sup_left (by rw [exE1A_def]; exact mem_zpowers _)
  have hb : swap (0 : Fin 3) 2 ∈ exE1A ⊔ exE1B :=
    mem_sup_right (by rw [exE1B_def]; exact mem_zpowers _)
  have hc : swap (1 : Fin 3) 2 ∈ exE1A ⊔ exE1B := by
    have heq : swap (1 : Fin 3) 2 = swap 0 1 * swap 0 2 * swap 0 1 := by decide
    exact heq ▸ mul_mem (mul_mem ha hb) ha
  let S : Finset (Perm (Fin 3)) := {swap 0 1, swap 0 2, swap 1 2}
  have hSmem : ∀ τ ∈ S, τ ∈ exE1A ⊔ exE1B := by
    intro τ hτ
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hswaps : ∀ x y : Fin 3, x ≠ y → swap x y ∈ S := by decide
  intro σ _
  refine Equiv.Perm.swap_induction_on σ (one_mem _) ?_
  intro f x y hxy hf
  exact mul_mem (hSmem _ (hswaps x y hxy)) hf

/-- The subgroups `exE1A` and `exE1B` are almost disjoint (`exE1A ⊓ exE1B = ⊥`). -/
theorem exE1_inf_eq_bot : exE1A ⊓ exE1B = ⊥ := by
  rw [eq_bot_iff]
  intro σ ⟨hA, hB⟩
  rw [exE1A_def] at hA
  rw [exE1B_def] at hB
  rcases (mem_zpowers_of_mul_self_eq_one (swap_mul_self 0 1)).mp hA with rfl | rfl
  · exact mem_bot.mpr rfl
  · rcases (mem_zpowers_of_mul_self_eq_one (swap_mul_self 0 2)).mp hB with h1 | hswap
    · exact mem_bot.mpr h1
    · exfalso
      revert hswap
      decide

/-- The generators `swap 0 1 ∈ exE1A` and `swap 0 2 ∈ exE1B` do not form a separated pair in
`exE1A ⊔ exE1B` because `swap 0 1` is conjugate to `swap 0 2` inside `Perm (Fin 3)`. -/
theorem exE1_not_isPairSeparatedInJoin :
    ¬ IsPairSeparatedInJoin exE1A exE1B
        ⟨swap 0 1, by rw [exE1A_def]; exact mem_zpowers _⟩
        ⟨swap 0 2, by rw [exE1B_def]; exact mem_zpowers _⟩ := by
  rw [isPairSeparatedInJoin_iff]
  rintro ⟨hleft, _⟩
  rcases hleft with ha1 | hnotmem
  · have hne : swap (0 : Fin 3) 1 ≠ 1 := by decide
    exact hne (congrArg Subtype.val ha1)
  · apply hnotmem
    let c : ↥(exE1A ⊔ exE1B) := ⟨swap 1 2, exE1_sup_eq_top.symm ▸ Subgroup.mem_top _⟩
    let b0 : exE1B := ⟨swap 0 2, by rw [exE1B_def]; exact mem_zpowers _⟩
    have hconj :
        (inclusion (le_sup_left : exE1A ≤ exE1A ⊔ exE1B)
          ⟨swap 0 1, by rw [exE1A_def]; exact mem_zpowers _⟩) =
          c * inclusion le_sup_right b0 * c⁻¹ := by
      apply Subtype.ext
      change swap (0 : Fin 3) 1 = swap 1 2 * swap 0 2 * (swap 1 2)⁻¹
      decide
    rw [hconj]
    have hb0 : inclusion (le_sup_right : exE1B ≤ exE1A ⊔ exE1B) b0 ∈
        Subgroup.normalClosure ({inclusion le_sup_right b0} : Set ↥(exE1A ⊔ exE1B)) :=
      Subgroup.subset_normalClosure (Set.mem_singleton _)
    exact Subgroup.normalClosure_normal.conj_mem _ hb0 c

/-- For `(exE1A, exE1B)` in `Perm (Fin 3)`, `exE1A` is not `exE1B`-separated, `(id, 1)` is not
join-compatible, and `(exE1A, exE1B)` is not independent. -/
theorem exE1_not_isIndependent :
    ¬ IsSeparatedFrom exE1A exE1B ∧
      ¬ IsJoinCompatible exE1A exE1B (MonoidHom.id exE1A) 1 ∧
      ¬ IsIndependent exE1A exE1B := by
  have hnotsep : ¬ IsSeparatedFrom exE1A exE1B := by
    intro hsep
    let a0 : exE1A := ⟨swap 0 1, by rw [exE1A_def]; exact mem_zpowers _⟩
    let b0 : exE1B := ⟨swap 0 2, by rw [exE1B_def]; exact mem_zpowers _⟩
    let c : ↥(exE1A ⊔ exE1B) := ⟨swap 1 2, exE1_sup_eq_top.symm ▸ Subgroup.mem_top _⟩
    have hconj : inclusion (le_sup_left : exE1A ≤ exE1A ⊔ exE1B) a0 =
        c * inclusion le_sup_right b0 * c⁻¹ := by
      apply Subtype.ext
      change swap (0 : Fin 3) 1 = swap 1 2 * swap 0 2 * (swap 1 2)⁻¹
      decide
    have hmemN : inclusion (le_sup_left : exE1A ≤ exE1A ⊔ exE1B) a0 ∈
        normalClosureOfIn exE1B (exE1A ⊔ exE1B) := by
      rw [hconj]
      exact (instNormalNormalClosureOfIn exE1B (exE1A ⊔ exE1B)).conj_mem _
        (subset_normalClosureOfIn b0.2) c
    have hbot : inclusion (le_sup_left : exE1A ≤ exE1A ⊔ exE1B) a0 ∈ (⊥ : Subgroup _) :=
      (isSeparatedFrom_iff exE1A exE1B).mp hsep ▸ ⟨a0.2, hmemN⟩
    have ha1 : swap (0 : Fin 3) 1 = 1 :=
      congrArg Subtype.val (mem_bot.mp hbot)
    revert ha1
    decide
  have hnotcomp : ¬ IsJoinCompatible exE1A exE1B (MonoidHom.id exE1A) 1 :=
    mt (isSeparatedFrom_iff_isJoinCompatible_id_one exE1A exE1B).mpr hnotsep
  exact ⟨hnotsep, hnotcomp,
    not_isIndependent_of_exists_not_isPairSeparatedInJoin ⟨_, _, exE1_not_isPairSeparatedInJoin⟩⟩

end ExampleE1

/-! ### Independent Non-Normal Pair in `Perm (Fin 4)` -/

section ExampleMainEg

/-- Generator `swap 0 1` of the first subgroup in the `Perm (Fin 4)` dihedral example. -/
def exMainEgGenA : Perm (Fin 4) :=
  swap (0 : Fin 4) 1

/-- Explicit unfolding formula for `exMainEgGenA`. -/
theorem exMainEgGenA_def : exMainEgGenA = swap (0 : Fin 4) 1 := by
  rfl

/-- Generator `swap 0 2 * swap 1 3` of the second subgroup in the `Perm (Fin 4)` dihedral
example. -/
def exMainEgGenB : Perm (Fin 4) :=
  swap (0 : Fin 4) 2 * swap 1 3

/-- Explicit unfolding formula for `exMainEgGenB`. -/
theorem exMainEgGenB_def : exMainEgGenB = swap (0 : Fin 4) 2 * swap 1 3 := by
  rfl

/-- The order-2 subgroup of `Perm (Fin 4)` generated by `exMainEgGenA = swap 0 1`. -/
def exMainEgA : Subgroup (Perm (Fin 4)) :=
  zpowers exMainEgGenA

/-- Explicit unfolding formula for `exMainEgA`. -/
theorem exMainEgA_def : exMainEgA = zpowers exMainEgGenA := by
  rfl

/-- The order-2 subgroup of `Perm (Fin 4)` generated by `exMainEgGenB = swap 0 2 * swap 1 3`. -/
def exMainEgB : Subgroup (Perm (Fin 4)) :=
  zpowers exMainEgGenB

/-- Explicit unfolding formula for `exMainEgB`. -/
theorem exMainEgB_def : exMainEgB = zpowers exMainEgGenB := by
  rfl

/-- The 8-element dihedral `Finset` generated by `exMainEgA` and `exMainEgB` inside
`Perm (Fin 4)`. -/
def exMainEgJoinSet : Finset (Perm (Fin 4)) :=
  {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2,
    swap 0 1 * (swap 0 2 * swap 1 3), (swap 0 2 * swap 1 3) * swap 0 1}

/-- Explicit unfolding formula for `exMainEgJoinSet`. -/
theorem exMainEgJoinSet_def :
    exMainEgJoinSet =
      {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2,
        swap 0 1 * (swap 0 2 * swap 1 3), (swap 0 2 * swap 1 3) * swap 0 1} := by
  rfl

/-- Membership in `exMainEgA ⊔ exMainEgB` is equivalent to membership in the 8-element dihedral
set `exMainEgJoinSet`. -/
theorem exMainEg_mem_sup_iff (σ : Perm (Fin 4)) :
    σ ∈ exMainEgA ⊔ exMainEgB ↔ σ ∈ exMainEgJoinSet := by
  constructor
  · intro hσ
    let H : Subgroup (Perm (Fin 4)) := subgroupOfClosedFinset exMainEgJoinSet
      (by rw [exMainEgJoinSet_def]; decide)
      (by rw [exMainEgJoinSet_def]; decide)
      (by rw [exMainEgJoinSet_def]; decide)
    have hle : exMainEgA ⊔ exMainEgB ≤ H := by
      refine sup_le ?_ ?_
      · rw [exMainEgA_def, zpowers_le]
        change exMainEgGenA ∈ exMainEgJoinSet
        rw [exMainEgGenA_def, exMainEgJoinSet_def]
        decide
      · rw [exMainEgB_def, zpowers_le]
        change exMainEgGenB ∈ exMainEgJoinSet
        rw [exMainEgGenB_def, exMainEgJoinSet_def]
        decide
    exact hle hσ
  · intro hσ
    have ha : exMainEgGenA ∈ exMainEgA ⊔ exMainEgB :=
      mem_sup_left (by rw [exMainEgA_def]; exact mem_zpowers _)
    have hb : exMainEgGenB ∈ exMainEgA ⊔ exMainEgB :=
      mem_sup_right (by rw [exMainEgB_def]; exact mem_zpowers _)
    have h23 : swap (2 : Fin 4) 3 = exMainEgGenB * exMainEgGenA * exMainEgGenB := by
      rw [exMainEgGenA_def, exMainEgGenB_def]
      decide
    have h0312 : swap (0 : Fin 4) 3 * swap 1 2 = exMainEgGenA * exMainEgGenB * exMainEgGenA := by
      rw [exMainEgGenA_def, exMainEgGenB_def]
      decide
    rw [exMainEgJoinSet_def] at hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact exMainEgGenA_def ▸ ha
    · rw [h23]
      exact mul_mem (mul_mem hb ha) hb
    · rw [← exMainEgGenA_def, h23]
      exact mul_mem ha (mul_mem (mul_mem hb ha) hb)
    · exact exMainEgGenB_def ▸ hb
    · rw [h0312]
      exact mul_mem (mul_mem ha hb) ha
    · rw [← exMainEgGenA_def, ← exMainEgGenB_def]
      exact mul_mem ha hb
    · rw [← exMainEgGenA_def, ← exMainEgGenB_def]
      exact mul_mem hb ha

/-- The 4-element `Finset` representing the normal closure of `exMainEgA` inside
`exMainEgA ⊔ exMainEgB`. -/
def exMainEgNormalClosureASet : Finset (Perm (Fin 4)) :=
  {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3}

/-- Explicit unfolding formula for `exMainEgNormalClosureASet`. -/
theorem exMainEgNormalClosureASet_def :
    exMainEgNormalClosureASet = {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} := by
  rfl

/-- An element of `↥(exMainEgA ⊔ exMainEgB)` belongs to
`normalClosureOfIn exMainEgA (exMainEgA ⊔ exMainEgB)` if and only if its underlying permutation
belongs to `exMainEgNormalClosureASet`. -/
theorem exMainEg_mem_normalClosure_A_iff (x : ↥(exMainEgA ⊔ exMainEgB)) :
    x ∈ normalClosureOfIn exMainEgA (exMainEgA ⊔ exMainEgB) ↔
      (x : Perm (Fin 4)) ∈ exMainEgNormalClosureASet := by
  constructor
  · intro hx
    let H : Subgroup (Perm (Fin 4)) := subgroupOfClosedFinset exMainEgNormalClosureASet
      (by rw [exMainEgNormalClosureASet_def]; decide)
      (by rw [exMainEgNormalClosureASet_def]; decide)
      (by rw [exMainEgNormalClosureASet_def]; decide)
    let N : Subgroup ↥(exMainEgA ⊔ exMainEgB) := H.subgroupOf (exMainEgA ⊔ exMainEgB)
    have hconj : ∀ g ∈ exMainEgJoinSet, ∀ n ∈ exMainEgNormalClosureASet,
        g * n * g⁻¹ ∈ exMainEgNormalClosureASet := by
      rw [exMainEgJoinSet_def, exMainEgNormalClosureASet_def]
      decide
    have hN : N.Normal :=
      ⟨fun n hn g ↦ hconj g.1 ((exMainEg_mem_sup_iff g.1).mp g.2) n.1 hn⟩
    have hle : normalClosureOfIn exMainEgA (exMainEgA ⊔ exMainEgB) ≤ N := by
      rw [normalClosureOfIn_le_iff]
      intro y hy
      have hyA : (y : Perm (Fin 4)) ∈ exMainEgA := hy
      have hyA' : (y : Perm (Fin 4)) ∈ zpowers exMainEgGenA := by
        simpa [exMainEgA_def] using hyA
      have hgen2 : exMainEgGenA * exMainEgGenA = 1 := by
        rw [exMainEgGenA_def]; decide
      rcases (mem_zpowers_of_mul_self_eq_one hgen2).mp hyA' with h1 | hg
      · change (y : Perm (Fin 4)) ∈ exMainEgNormalClosureASet
        rw [h1, exMainEgNormalClosureASet_def]
        decide
      · change (y : Perm (Fin 4)) ∈ exMainEgNormalClosureASet
        rw [hg, exMainEgGenA_def, exMainEgNormalClosureASet_def]
        decide
    exact hle hx
  · intro hx
    let a0 : ↥(exMainEgA ⊔ exMainEgB) :=
      ⟨swap 0 1, mem_sup_left (by rw [exMainEgA_def, exMainEgGenA_def]; exact mem_zpowers _)⟩
    let b0 : ↥(exMainEgA ⊔ exMainEgB) :=
      ⟨exMainEgGenB, mem_sup_right (by rw [exMainEgB_def]; exact mem_zpowers _)⟩
    have ha0_mem : (a0 : Perm (Fin 4)) ∈ exMainEgA := by
      change swap (0 : Fin 4) 1 ∈ exMainEgA
      rw [exMainEgA_def, exMainEgGenA_def]
      exact mem_zpowers _
    have ha0 : a0 ∈ normalClosureOfIn exMainEgA (exMainEgA ⊔ exMainEgB) :=
      subset_normalClosureOfIn ha0_mem
    have ha23_eq : (b0 * a0 * b0⁻¹ : ↥(exMainEgA ⊔ exMainEgB)).1 = swap 2 3 := by
      change exMainEgGenB * swap 0 1 * exMainEgGenB⁻¹ = swap 2 3
      rw [exMainEgGenB_def]
      decide
    have ha23 : b0 * a0 * b0⁻¹ ∈ normalClosureOfIn exMainEgA (exMainEgA ⊔ exMainEgB) :=
      (instNormalNormalClosureOfIn exMainEgA (exMainEgA ⊔ exMainEgB)).conj_mem _ ha0 b0
    rw [exMainEgNormalClosureASet_def] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx1 | hx01 | hx23 | hxprod
    · have : x = 1 := Subtype.ext hx1
      exact this ▸ one_mem _
    · have : x = a0 := Subtype.ext hx01
      exact this ▸ ha0
    · have : x = b0 * a0 * b0⁻¹ := Subtype.ext (hx23.trans ha23_eq.symm)
      exact this ▸ ha23
    · have : x = a0 * (b0 * a0 * b0⁻¹) := Subtype.ext (by
        change x.1 = a0.1 * (b0 * a0 * b0⁻¹).1
        rw [hxprod, ha23_eq])
      exact this ▸ mul_mem ha0 ha23

/-- The 4-element `Finset` representing the normal closure of `exMainEgB` inside
`exMainEgA ⊔ exMainEgB`. -/
def exMainEgNormalClosureBSet : Finset (Perm (Fin 4)) :=
  {1, swap 0 2 * swap 1 3, swap 0 1 * swap 2 3, swap 0 3 * swap 1 2}

/-- Explicit unfolding formula for `exMainEgNormalClosureBSet`. -/
theorem exMainEgNormalClosureBSet_def :
    exMainEgNormalClosureBSet =
      {1, swap 0 2 * swap 1 3, swap 0 1 * swap 2 3, swap 0 3 * swap 1 2} := by
  rfl

/-- An element of `↥(exMainEgA ⊔ exMainEgB)` belongs to
`normalClosureOfIn exMainEgB (exMainEgA ⊔ exMainEgB)` if and only if its underlying permutation
belongs to `exMainEgNormalClosureBSet`. -/
theorem exMainEg_mem_normalClosure_B_iff (x : ↥(exMainEgA ⊔ exMainEgB)) :
    x ∈ normalClosureOfIn exMainEgB (exMainEgA ⊔ exMainEgB) ↔
      (x : Perm (Fin 4)) ∈ exMainEgNormalClosureBSet := by
  constructor
  · intro hx
    let H : Subgroup (Perm (Fin 4)) := subgroupOfClosedFinset exMainEgNormalClosureBSet
      (by rw [exMainEgNormalClosureBSet_def]; decide)
      (by rw [exMainEgNormalClosureBSet_def]; decide)
      (by rw [exMainEgNormalClosureBSet_def]; decide)
    let N : Subgroup ↥(exMainEgA ⊔ exMainEgB) := H.subgroupOf (exMainEgA ⊔ exMainEgB)
    have hconj : ∀ g ∈ exMainEgJoinSet, ∀ n ∈ exMainEgNormalClosureBSet,
        g * n * g⁻¹ ∈ exMainEgNormalClosureBSet := by
      rw [exMainEgJoinSet_def, exMainEgNormalClosureBSet_def]
      decide
    have hN : N.Normal :=
      ⟨fun n hn g ↦ hconj g.1 ((exMainEg_mem_sup_iff g.1).mp g.2) n.1 hn⟩
    have hle : normalClosureOfIn exMainEgB (exMainEgA ⊔ exMainEgB) ≤ N := by
      rw [normalClosureOfIn_le_iff]
      intro y hy
      have hyB : (y : Perm (Fin 4)) ∈ exMainEgB := hy
      have hyB' : (y : Perm (Fin 4)) ∈ zpowers exMainEgGenB := by
        simpa [exMainEgB_def] using hyB
      have hgen2 : exMainEgGenB * exMainEgGenB = 1 := by
        rw [exMainEgGenB_def]; decide
      rcases (mem_zpowers_of_mul_self_eq_one hgen2).mp hyB' with h1 | hg
      · change (y : Perm (Fin 4)) ∈ exMainEgNormalClosureBSet
        rw [h1, exMainEgNormalClosureBSet_def]
        decide
      · change (y : Perm (Fin 4)) ∈ exMainEgNormalClosureBSet
        rw [hg, exMainEgGenB_def, exMainEgNormalClosureBSet_def]
        decide
    exact hle hx
  · intro hx
    let a0 : ↥(exMainEgA ⊔ exMainEgB) :=
      ⟨swap 0 1, mem_sup_left (by rw [exMainEgA_def, exMainEgGenA_def]; exact mem_zpowers _)⟩
    let b0 : ↥(exMainEgA ⊔ exMainEgB) :=
      ⟨exMainEgGenB, mem_sup_right (by rw [exMainEgB_def]; exact mem_zpowers _)⟩
    have hb0_mem : (b0 : Perm (Fin 4)) ∈ exMainEgB := by
      change exMainEgGenB ∈ exMainEgB
      rw [exMainEgB_def]
      exact mem_zpowers _
    have hb0 : b0 ∈ normalClosureOfIn exMainEgB (exMainEgA ⊔ exMainEgB) :=
      subset_normalClosureOfIn hb0_mem
    have hbconj_eq : (a0 * b0 * a0⁻¹ : ↥(exMainEgA ⊔ exMainEgB)).1 = swap 0 3 * swap 1 2 := by
      change swap 0 1 * exMainEgGenB * (swap 0 1)⁻¹ = swap 0 3 * swap 1 2
      rw [exMainEgGenB_def]
      decide
    have hbprod_eq :
        (b0 * (a0 * b0 * a0⁻¹) : ↥(exMainEgA ⊔ exMainEgB)).1 = swap 0 1 * swap 2 3 := by
      change exMainEgGenB * (swap 0 1 * exMainEgGenB * (swap 0 1)⁻¹) = swap 0 1 * swap 2 3
      rw [exMainEgGenB_def]
      decide
    have hbconj : a0 * b0 * a0⁻¹ ∈ normalClosureOfIn exMainEgB (exMainEgA ⊔ exMainEgB) :=
      (instNormalNormalClosureOfIn exMainEgB (exMainEgA ⊔ exMainEgB)).conj_mem _ hb0 a0
    rw [exMainEgNormalClosureBSet_def] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx1 | hxb | hx0123 | hx0312
    · have : x = 1 := Subtype.ext hx1
      exact this ▸ one_mem _
    · have : x = b0 := Subtype.ext (hxb.trans exMainEgGenB_def.symm)
      exact this ▸ hb0
    · have : x = b0 * (a0 * b0 * a0⁻¹) := Subtype.ext (hx0123.trans hbprod_eq.symm)
      exact this ▸ mul_mem hb0 hbconj
    · have : x = a0 * b0 * a0⁻¹ := Subtype.ext (hx0312.trans hbconj_eq.symm)
      exact this ▸ hbconj

/-- The subgroups `exMainEgA` and `exMainEgB` are mutually separated inside their join. -/
theorem exMainEg_separated :
    IsSeparatedFrom exMainEgA exMainEgB ∧ IsSeparatedFrom exMainEgB exMainEgA := by
  constructor
  · rw [isSeparatedFrom_iff, eq_bot_iff]
    intro x ⟨hxA, hxNB⟩
    have hxBset : (x : Perm (Fin 4)) ∈ exMainEgNormalClosureBSet :=
      (exMainEg_mem_normalClosure_B_iff x).mp hxNB
    have hgenA2 : exMainEgGenA * exMainEgGenA = 1 := by rw [exMainEgGenA_def]; decide
    have hxA' : (x : Perm (Fin 4)) ∈ zpowers exMainEgGenA := by
      have h : (x : Perm (Fin 4)) ∈ exMainEgA := hxA
      simpa [exMainEgA_def] using h
    rcases (mem_zpowers_of_mul_self_eq_one hgenA2).mp hxA' with h1 | hg
    · exact mem_bot.mpr (Subtype.ext h1)
    · exfalso
      rw [hg, exMainEgGenA_def, exMainEgNormalClosureBSet_def] at hxBset
      revert hxBset
      decide
  · rw [← inf_normalClosureOfIn_left_eq_bot_iff, eq_bot_iff]
    intro x ⟨hxB, hxNA⟩
    have hxAset : (x : Perm (Fin 4)) ∈ exMainEgNormalClosureASet :=
      (exMainEg_mem_normalClosure_A_iff x).mp hxNA
    have hgenB2 : exMainEgGenB * exMainEgGenB = 1 := by rw [exMainEgGenB_def]; decide
    have hxB' : (x : Perm (Fin 4)) ∈ zpowers exMainEgGenB := by
      have h : (x : Perm (Fin 4)) ∈ exMainEgB := hxB
      simpa [exMainEgB_def] using h
    rcases (mem_zpowers_of_mul_self_eq_one hgenB2).mp hxB' with h1 | hg
    · exact mem_bot.mpr (Subtype.ext h1)
    · exfalso
      rw [hg, exMainEgGenB_def, exMainEgNormalClosureASet_def] at hxAset
      revert hxAset
      decide

/-- The subgroups `exMainEgA` and `exMainEgB` of `Perm (Fin 4)` are independent. -/
theorem exMainEg_isIndependent : IsIndependent exMainEgA exMainEgB := by
  rw [isIndependent_iff]
  intro α β
  have hgenA2 : exMainEgGenA * exMainEgGenA = 1 := by rw [exMainEgGenA_def]; decide
  have hgenB2 : exMainEgGenB * exMainEgGenB = 1 := by rw [exMainEgGenB_def]; decide
  have hα : α = 1 ∨ α = MonoidHom.id exMainEgA := by
    revert α
    rw [exMainEgA_def]
    exact end_zpowers_eq_one_or_id hgenA2
  have hβ : β = 1 ∨ β = MonoidHom.id exMainEgB := by
    revert β
    rw [exMainEgB_def]
    exact end_zpowers_eq_one_or_id hgenB2
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
  · exact isJoinCompatible_one_one exMainEgA exMainEgB
  · exact (isJoinCompatible_comm exMainEgA exMainEgB 1 (MonoidHom.id exMainEgB)).mpr
      ((isSeparatedFrom_iff_isJoinCompatible_id_one exMainEgB exMainEgA).mp exMainEg_separated.2)
  · exact (isSeparatedFrom_iff_isJoinCompatible_id_one exMainEgA exMainEgB).mp
      exMainEg_separated.1
  · exact isJoinCompatible_id_id exMainEgA exMainEgB

/-- Neither `exMainEgA` nor `exMainEgB` is normal inside `exMainEgA ⊔ exMainEgB`. -/
theorem exMainEg_not_normal_in_join :
    ¬ (exMainEgA.subgroupOf (exMainEgA ⊔ exMainEgB)).Normal ∧
      ¬ (exMainEgB.subgroupOf (exMainEgA ⊔ exMainEgB)).Normal := by
  constructor
  · intro hNA
    have heq := normalClosureOfIn_eq_subgroupOf exMainEgA (exMainEgA ⊔ exMainEgB) hNA
    let x : ↥(exMainEgA ⊔ exMainEgB) :=
      ⟨swap 2 3, (exMainEg_mem_sup_iff (swap 2 3)).mpr (by rw [exMainEgJoinSet_def]; decide)⟩
    have hxN : x ∈ normalClosureOfIn exMainEgA (exMainEgA ⊔ exMainEgB) :=
      (exMainEg_mem_normalClosure_A_iff x).mpr (by rw [exMainEgNormalClosureASet_def]; decide)
    rw [heq] at hxN
    change swap (2 : Fin 4) 3 ∈ exMainEgA at hxN
    rw [exMainEgA_def] at hxN
    have hgenA2 : exMainEgGenA * exMainEgGenA = 1 := by rw [exMainEgGenA_def]; decide
    have hmem := (mem_zpowers_of_mul_self_eq_one hgenA2).mp hxN
    rw [exMainEgGenA_def] at hmem
    revert hmem
    decide
  · intro hNB
    have heq := normalClosureOfIn_eq_subgroupOf exMainEgB (exMainEgA ⊔ exMainEgB) hNB
    let x : ↥(exMainEgA ⊔ exMainEgB) :=
      ⟨swap 0 1 * swap 2 3,
        (exMainEg_mem_sup_iff (swap 0 1 * swap 2 3)).mpr (by rw [exMainEgJoinSet_def]; decide)⟩
    have hxN : x ∈ normalClosureOfIn exMainEgB (exMainEgA ⊔ exMainEgB) :=
      (exMainEg_mem_normalClosure_B_iff x).mpr (by rw [exMainEgNormalClosureBSet_def]; decide)
    rw [heq] at hxN
    change swap (0 : Fin 4) 1 * swap 2 3 ∈ exMainEgB at hxN
    rw [exMainEgB_def] at hxN
    have hgenB2 : exMainEgGenB * exMainEgGenB = 1 := by rw [exMainEgGenB_def]; decide
    have hmem := (mem_zpowers_of_mul_self_eq_one hgenB2).mp hxN
    rw [exMainEgGenB_def] at hmem
    revert hmem
    decide

/-- The element `swap 0 1 * swap 2 3` is a non-identity element lying in the intersection of
`normalClosureOfIn exMainEgA (exMainEgA ⊔ exMainEgB)` and
`normalClosureOfIn exMainEgB (exMainEgA ⊔ exMainEgB)`, so that intersection is nontrivial. -/
theorem exMainEg_normalClosures_nontrivial_inf :
    (∃ x : ↥(exMainEgA ⊔ exMainEgB),
      (x : Perm (Fin 4)) = swap 0 1 * swap 2 3 ∧
      x ≠ 1 ∧
      x ∈ normalClosureOfIn exMainEgA (exMainEgA ⊔ exMainEgB) ⊓
        normalClosureOfIn exMainEgB (exMainEgA ⊔ exMainEgB)) ∧
    normalClosureOfIn exMainEgA (exMainEgA ⊔ exMainEgB) ⊓
      normalClosureOfIn exMainEgB (exMainEgA ⊔ exMainEgB) ≠ ⊥ := by
  let x : ↥(exMainEgA ⊔ exMainEgB) :=
    ⟨swap 0 1 * swap 2 3,
      (exMainEg_mem_sup_iff (swap 0 1 * swap 2 3)).mpr (by rw [exMainEgJoinSet_def]; decide)⟩
  have hxne : x ≠ 1 := by
    intro h1
    have hval : swap (0 : Fin 4) 1 * swap 2 3 = 1 := congrArg Subtype.val h1
    revert hval
    decide
  have hxmem : x ∈ normalClosureOfIn exMainEgA (exMainEgA ⊔ exMainEgB) ⊓
      normalClosureOfIn exMainEgB (exMainEgA ⊔ exMainEgB) :=
    ⟨(exMainEg_mem_normalClosure_A_iff x).mpr (by rw [exMainEgNormalClosureASet_def]; decide),
     (exMainEg_mem_normalClosure_B_iff x).mpr (by rw [exMainEgNormalClosureBSet_def]; decide)⟩
  refine ⟨⟨x, rfl, hxne, hxmem⟩, ?_⟩
  intro hbot
  rw [hbot, mem_bot] at hxmem
  exact hxne hxmem

/-- The generators `exMainEgGenA` and `exMainEgGenB` do not commute, yet both have order `2`
dividing the order `4` of their product `exMainEgGenA * exMainEgGenB`. -/
theorem exMainEg_noncommuting_order_dvd :
    exMainEgGenA * exMainEgGenB ≠ exMainEgGenB * exMainEgGenA ∧
      orderOf exMainEgGenA = 2 ∧
      orderOf exMainEgGenB = 2 ∧
      orderOf (exMainEgGenA * exMainEgGenB) = 4 ∧
      orderOf exMainEgGenA ∣ orderOf (exMainEgGenA * exMainEgGenB) ∧
      orderOf exMainEgGenB ∣ orderOf (exMainEgGenA * exMainEgGenB) := by
  have hnc : exMainEgGenA * exMainEgGenB ≠ exMainEgGenB * exMainEgGenA := by
    rw [exMainEgGenA_def, exMainEgGenB_def]
    decide
  have hoA : orderOf exMainEgGenA = 2 := by
    apply orderOf_eq_prime
    · rw [exMainEgGenA_def]; decide
    · rw [exMainEgGenA_def]; decide
  have hoB : orderOf exMainEgGenB = 2 := by
    apply orderOf_eq_prime
    · rw [exMainEgGenB_def]; decide
    · rw [exMainEgGenB_def]; decide
  have hoAB : orderOf (exMainEgGenA * exMainEgGenB) = 4 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 4)]
    refine ⟨by rw [exMainEgGenA_def, exMainEgGenB_def]; decide, ?_⟩
    intro m hm4 hm0
    interval_cases m <;> (rw [exMainEgGenA_def, exMainEgGenB_def]; decide)
  exact ⟨hnc, hoA, hoB, hoAB, by rw [hoA, hoAB]; norm_num, by rw [hoB, hoAB]; norm_num⟩

end ExampleMainEg

end Papers.arxiv_2603_11309
