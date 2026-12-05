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
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2603_11309.NormalityCriteria
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases

/-!
# Infinite Dihedral, Order-Divisibility, and Conjugacy Examples

Formalizes the infinite dihedral example, the `S_3` order-divisibility
example, and the unlabelled `S_4` conjugacy-fusion example from Section 2.2 of
Alexa Gopaulsingh, *When are Two Subgroups Independent?* (`arXiv:2603.11309v2`,
`When_are_Two_Subgroups_Independent.tex`), using
`TauCeti.dihedralHom` for the parity homomorphisms on `DihedralGroup 0`.

## Main declarations

- `Papers.arxiv_2603_11309.exDInfA`, `Papers.arxiv_2603_11309.exDInfB`,
  `Papers.arxiv_2603_11309.dInfParityHom`, `Papers.arxiv_2603_11309.exDInf_sup_eq_top`,
  `Papers.arxiv_2603_11309.exDInf_normalClosure_A_eq_ker`,
  `Papers.arxiv_2603_11309.exDInf_normalClosure_B_eq_ker`,
  `Papers.arxiv_2603_11309.exDInf_mem_normalClosure_A_iff`,
  `Papers.arxiv_2603_11309.exDInf_mem_normalClosure_B_iff`,
  `Papers.arxiv_2603_11309.exDInf_r_mem_normalClosure_A_iff`,
  `Papers.arxiv_2603_11309.exDInf_sr_mem_normalClosure_A_iff`,
  `Papers.arxiv_2603_11309.exDInf_r_mem_normalClosure_B_iff`,
  `Papers.arxiv_2603_11309.exDInf_sr_mem_normalClosure_B_iff`,
  `Papers.arxiv_2603_11309.exDInf_separated`,
  `Papers.arxiv_2603_11309.exDInf_isIndependent`,
  `Papers.arxiv_2603_11309.exDInf_not_normal_in_join`: mutual separation and independence of
  two non-normal generating reflection subgroups in `DihedralGroup 0`.
- `Papers.arxiv_2603_11309.exE2A`, `Papers.arxiv_2603_11309.exE2GenB`,
  `Papers.arxiv_2603_11309.exE2B`, `Papers.arxiv_2603_11309.exE2_order_check`,
  `Papers.arxiv_2603_11309.exE2_not_isIndependent`: order-divisibility failure detecting
  dependence in `Perm (Fin 3)`.
- `Papers.arxiv_2603_11309.exConjA`, `Papers.arxiv_2603_11309.exConjGenB`,
  `Papers.arxiv_2603_11309.exConjB`, `Papers.arxiv_2603_11309.exConj_sup_eq_top`,
  `Papers.arxiv_2603_11309.exConj_not_isConj_in_A`,
  `Papers.arxiv_2603_11309.exConj_isConj_in_join`,
  `Papers.arxiv_2603_11309.exConj_not_isIndependent`: conjugacy-class fusion in `Perm (Fin 4)`
  witnessing dependence.

## Source correspondence

- `When_are_Two_Subgroups_Independent.tex`, Section 2.2:
  - Example `\label{ZalansFavourite}` (lines 466–476): `exDInfA`, `exDInfB`, `dInfParityHom`,
    `exDInf_sup_eq_top`, `exDInf_normalClosure_A_eq_ker`, `exDInf_normalClosure_B_eq_ker`,
    `exDInf_mem_normalClosure_A_iff`, `exDInf_mem_normalClosure_B_iff`,
    `exDInf_r_mem_normalClosure_A_iff`, `exDInf_sr_mem_normalClosure_A_iff`,
    `exDInf_r_mem_normalClosure_B_iff`, `exDInf_sr_mem_normalClosure_B_iff`, `exDInf_separated`,
    `exDInf_isIndependent`, `exDInf_not_normal_in_join`.
  - Example `\label{E2}` (lines 512–515): `exE2A`, `exE2GenB`, `exE2B`, `exE2_order_check`,
    `exE2_not_isIndependent`.
  - Unlabelled conjugacy example (lines 578–581): `exConjA`, `exConjGenB`, `exConjB`,
    `exConj_sup_eq_top`, `exConj_not_isConj_in_A`, `exConj_isConj_in_join`,
    `exConj_not_isIndependent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_11309

open Subgroup Equiv

section InternalHelpers

private theorem mem_zpowers_of_mul_self_eq_one {G : Type*} [Group G] {g x : G}
    (hg : g * g = 1) : x ∈ zpowers g ↔ x = 1 ∨ x = g := by
  have hnat : ∀ k : ℕ, g ^ k = 1 ∨ g ^ k = g := fun k ↦ by
    induction k with
    | zero => exact Or.inl (pow_zero g)
    | succ k ih =>
      rw [pow_succ]
      rcases ih with hk | hk
      · exact Or.inr (by rw [hk, one_mul])
      · exact Or.inl (by rw [hk, hg])
  constructor
  · rintro ⟨n, rfl⟩
    cases n with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      change g ^ Int.negSucc k = 1 ∨ g ^ Int.negSucc k = g
      rw [zpow_negSucc]
      rcases hnat (k + 1) with hk | hk
      · exact Or.inl (by rw [hk, inv_one])
      · exact Or.inr (by rw [hk, inv_eq_of_mul_eq_one_right hg])
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers x

private theorem end_zpowers_eq_one_or_id {G : Type*} [Group G] {g : G}
    (hg : g * g = 1) (α : zpowers g →* zpowers g) :
    α = 1 ∨ α = MonoidHom.id (zpowers g) := by
  let gen : zpowers g := ⟨g, mem_zpowers g⟩
  rcases (mem_zpowers_of_mul_self_eq_one hg).mp (α gen).2 with h1 | hg'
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

end InternalHelpers

/-! ### Infinite Dihedral Group `DihedralGroup 0` -/

section ExampleDInf

/-- First generating reflection subgroup `zpowers (sr 0)` of `DihedralGroup 0`. -/
def exDInfA : Subgroup (DihedralGroup 0) :=
  zpowers (DihedralGroup.sr (0 : ZMod 0))

/-- Explicit unfolding formula for `exDInfA`. -/
theorem exDInfA_def : exDInfA = zpowers (DihedralGroup.sr (0 : ZMod 0)) := by
  rfl

/-- Second generating reflection subgroup `zpowers (sr 1)` of `DihedralGroup 0`. -/
def exDInfB : Subgroup (DihedralGroup 0) :=
  zpowers (DihedralGroup.sr (1 : ZMod 0))

/-- Explicit unfolding formula for `exDInfB`. -/
theorem exDInfB_def : exDInfB = zpowers (DihedralGroup.sr (1 : ZMod 0)) := by
  rfl

/-- Parity homomorphism `DihedralGroup 0 →* Multiplicative (ZMod 2)` indexed by `c : ZMod 2`,
recording generator-occurrence parity (`c = 0` kills `sr 0`, `c = 1` kills `sr 1`). -/
def dInfParityHom (c : ZMod 2) : DihedralGroup 0 →* Multiplicative (ZMod 2) :=
  TauCeti.dihedralHom (s := Multiplicative.ofAdd c) (t := Multiplicative.ofAdd (c + 1))
    (by fin_cases c <;> decide) (by fin_cases c <;> decide) (pow_zero _)

/-- Explicit unfolding formula for `dInfParityHom`. -/
theorem dInfParityHom_def (c : ZMod 2) :
    dInfParityHom c =
      TauCeti.dihedralHom (s := Multiplicative.ofAdd c) (t := Multiplicative.ofAdd (c + 1))
        (by fin_cases c <;> decide) (by fin_cases c <;> decide) (pow_zero _) := by
  rfl

private theorem ofAdd_mul_ofAdd_succ (c : ZMod 2) :
    Multiplicative.ofAdd c * Multiplicative.ofAdd (c + 1) = Multiplicative.ofAdd (1 : ZMod 2) := by
  fin_cases c <;> decide

@[simp]
theorem dInfParityHom_r (c : ZMod 2) (k : ZMod 0) :
    dInfParityHom c (DihedralGroup.r k) = Multiplicative.ofAdd (ZMod.cast k : ZMod 2) := by
  rw [dInfParityHom_def, TauCeti.dihedralHom_r, ofAdd_mul_ofAdd_succ, ← ofAdd_zsmul, zsmul_one]
  rfl

@[simp]
theorem dInfParityHom_sr (c : ZMod 2) (k : ZMod 0) :
    dInfParityHom c (DihedralGroup.sr k) = Multiplicative.ofAdd ((ZMod.cast k : ZMod 2) + c) := by
  rw [dInfParityHom_def, TauCeti.dihedralHom_sr, ofAdd_mul_ofAdd_succ, ← ofAdd_zsmul, zsmul_one,
    ← ofAdd_add, add_comm]
  rfl

/-- The reflection subgroups `exDInfA` and `exDInfB` generate `DihedralGroup 0`. -/
theorem exDInf_sup_eq_top : exDInfA ⊔ exDInfB = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hs0 : (DihedralGroup.sr 0 : DihedralGroup 0) ∈ exDInfA ⊔ exDInfB :=
    mem_sup_left (by rw [exDInfA_def]; exact mem_zpowers _)
  have hs1 : (DihedralGroup.sr 1 : DihedralGroup 0) ∈ exDInfA ⊔ exDInfB :=
    mem_sup_right (by rw [exDInfB_def]; exact mem_zpowers _)
  have hr1 : (DihedralGroup.r 1 : DihedralGroup 0) ∈ exDInfA ⊔ exDInfB := by
    have hmul : (DihedralGroup.sr 0 : DihedralGroup 0) * DihedralGroup.sr 1 = DihedralGroup.r 1 :=
      by simp
    exact hmul ▸ mul_mem hs0 hs1
  cases x with
  | r k =>
    have hrk : (DihedralGroup.r k : DihedralGroup 0) = (DihedralGroup.r 1) ^ (ZMod.cast k : ℤ) :=
      (DihedralGroup.r_one_zpow (ZMod.cast k : ℤ)).symm
    exact hrk ▸ zpow_mem hr1 (ZMod.cast k : ℤ)
  | sr k =>
    have hsrk : (DihedralGroup.sr k : DihedralGroup 0) =
        DihedralGroup.sr 0 * (DihedralGroup.r 1) ^ (ZMod.cast k : ℤ) := by
      rw [DihedralGroup.r_one_zpow]
      simp only [DihedralGroup.sr_mul_r, zero_add]
      rfl
    exact hsrk ▸ mul_mem hs0 (zpow_mem hr1 (ZMod.cast k : ℤ))

/-- The normal closure of `exDInfA` in `DihedralGroup 0` equals `(dInfParityHom 0).ker`. -/
theorem exDInf_normalClosure_A_eq_ker :
    Subgroup.normalClosure (exDInfA : Set (DihedralGroup 0)) = (dInfParityHom 0).ker := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal (N := (dInfParityHom 0).ker) ?_
    intro x hx
    rw [SetLike.mem_coe, exDInfA_def] at hx
    rcases (mem_zpowers_of_mul_self_eq_one (DihedralGroup.sr_mul_self 0)).mp hx with rfl | rfl
    · exact one_mem _
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, dInfParityHom_sr]
      rfl
  · intro x hx
    rw [MonoidHom.mem_ker] at hx
    let N := Subgroup.normalClosure (exDInfA : Set (DihedralGroup 0))
    have hs0 : (DihedralGroup.sr 0 : DihedralGroup 0) ∈ N :=
      Subgroup.subset_normalClosure (by rw [SetLike.mem_coe, exDInfA_def]; exact mem_zpowers _)
    have hs2 : (DihedralGroup.sr 2 : DihedralGroup 0) ∈ N := by
      have hconj : (DihedralGroup.sr 1 : DihedralGroup 0) * DihedralGroup.sr 0 *
          (DihedralGroup.sr 1)⁻¹ = DihedralGroup.sr 2 := by
        simp; norm_num
      exact hconj ▸ Subgroup.normalClosure_normal.conj_mem
        (DihedralGroup.sr 0) hs0 (DihedralGroup.sr 1)
    have hr2 : (DihedralGroup.r 2 : DihedralGroup 0) ∈ N := by
      have hmul : (DihedralGroup.sr 0 : DihedralGroup 0) * DihedralGroup.sr 2 =
          DihedralGroup.r 2 := by simp
      exact hmul ▸ mul_mem hs0 hs2
    cases x with
    | r k =>
      rw [dInfParityHom_r, ofAdd_eq_one] at hx
      change ((ZMod.cast k : ℤ) : ZMod 2) = 0 at hx
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      rcases hx with ⟨m, hm⟩
      have hr2m : (DihedralGroup.r k : DihedralGroup 0) = (DihedralGroup.r 2) ^ m := by
        rw [DihedralGroup.r_zpow]; congr 1
      exact hr2m ▸ zpow_mem hr2 m
    | sr k =>
      rw [dInfParityHom_sr, add_zero, ofAdd_eq_one] at hx
      change ((ZMod.cast k : ℤ) : ZMod 2) = 0 at hx
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      rcases hx with ⟨m, hm⟩
      have hsr2m : (DihedralGroup.sr k : DihedralGroup 0) =
          DihedralGroup.sr 0 * (DihedralGroup.r 2) ^ m := by
        rw [DihedralGroup.r_zpow, DihedralGroup.sr_mul_r, zero_add]; congr 1
      exact hsr2m ▸ mul_mem hs0 (zpow_mem hr2 m)

/-- The normal closure of `exDInfB` in `DihedralGroup 0` equals `(dInfParityHom 1).ker`. -/
theorem exDInf_normalClosure_B_eq_ker :
    Subgroup.normalClosure (exDInfB : Set (DihedralGroup 0)) = (dInfParityHom 1).ker := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal (N := (dInfParityHom 1).ker) ?_
    intro x hx
    rw [SetLike.mem_coe, exDInfB_def] at hx
    rcases (mem_zpowers_of_mul_self_eq_one (DihedralGroup.sr_mul_self 1)).mp hx with rfl | rfl
    · exact one_mem _
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, dInfParityHom_sr]
      decide
  · intro x hx
    rw [MonoidHom.mem_ker] at hx
    let N := Subgroup.normalClosure (exDInfB : Set (DihedralGroup 0))
    have hs1 : (DihedralGroup.sr 1 : DihedralGroup 0) ∈ N :=
      Subgroup.subset_normalClosure (by rw [SetLike.mem_coe, exDInfB_def]; exact mem_zpowers _)
    have hsm1 : (DihedralGroup.sr (-1) : DihedralGroup 0) ∈ N := by
      have hconj : (DihedralGroup.sr 0 : DihedralGroup 0) * DihedralGroup.sr 1 *
          (DihedralGroup.sr 0)⁻¹ = DihedralGroup.sr (-1) := by simp
      exact hconj ▸ Subgroup.normalClosure_normal.conj_mem
        (DihedralGroup.sr 1) hs1 (DihedralGroup.sr 0)
    have hr2 : (DihedralGroup.r 2 : DihedralGroup 0) ∈ N := by
      have hmul : (DihedralGroup.sr (-1) : DihedralGroup 0) * DihedralGroup.sr 1 =
          DihedralGroup.r 2 := by simp; norm_num
      exact hmul ▸ mul_mem hsm1 hs1
    cases x with
    | r k =>
      rw [dInfParityHom_r, ofAdd_eq_one] at hx
      change ((ZMod.cast k : ℤ) : ZMod 2) = 0 at hx
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      rcases hx with ⟨m, hm⟩
      have hr2m : (DihedralGroup.r k : DihedralGroup 0) = (DihedralGroup.r 2) ^ m := by
        rw [DihedralGroup.r_zpow]; congr 1
      exact hr2m ▸ zpow_mem hr2 m
    | sr k =>
      rw [dInfParityHom_sr, ofAdd_eq_one] at hx
      have hk1 : (((ZMod.cast k : ℤ) - 1 : ℤ) : ZMod 2) = 0 := by
        rw [Int.cast_sub, Int.cast_one]
        have h11 : (1 : ZMod 2) = -1 := by decide
        rw [sub_eq_add_neg, ← h11]
        exact hx
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hk1
      rcases hk1 with ⟨m, hm⟩
      have hsr2m : (DihedralGroup.sr k : DihedralGroup 0) =
          DihedralGroup.sr 1 * (DihedralGroup.r 2) ^ m := by
        rw [DihedralGroup.r_zpow, DihedralGroup.sr_mul_r]
        congr 1
        change (ZMod.cast k : ℤ) = 1 + 2 * m
        omega
      exact hsr2m ▸ mul_mem hs1 (zpow_mem hr2 m)

private theorem intCast_zmod2_eq_zero_iff_even (n : ℤ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_exists_two_nsmul]
  exact ⟨fun ⟨m, h⟩ ↦ ⟨m, by omega⟩, fun ⟨m, h⟩ ↦ ⟨m, by omega⟩⟩

/-- Membership in `Subgroup.normalClosure exDInfA` is equivalent to `dInfParityHom 0 x = 1`
(an even number of `sr 1` occurrences). -/
theorem exDInf_mem_normalClosure_A_iff (x : DihedralGroup 0) :
    x ∈ Subgroup.normalClosure (exDInfA : Set (DihedralGroup 0)) ↔ dInfParityHom 0 x = 1 := by
  rw [exDInf_normalClosure_A_eq_ker, MonoidHom.mem_ker]

/-- Membership in `Subgroup.normalClosure exDInfB` is equivalent to `dInfParityHom 1 x = 1`
(an even number of `sr 0` occurrences). -/
theorem exDInf_mem_normalClosure_B_iff (x : DihedralGroup 0) :
    x ∈ Subgroup.normalClosure (exDInfB : Set (DihedralGroup 0)) ↔ dInfParityHom 1 x = 1 := by
  rw [exDInf_normalClosure_B_eq_ker, MonoidHom.mem_ker]

/-- A rotation `r k` belongs to `Subgroup.normalClosure exDInfA` iff `Even (ZMod.cast k : ℤ)`
(even number of `sr 1` occurrences). -/
theorem exDInf_r_mem_normalClosure_A_iff (k : ZMod 0) :
    DihedralGroup.r k ∈ Subgroup.normalClosure (exDInfA : Set (DihedralGroup 0)) ↔
      Even (ZMod.cast k : ℤ) := by
  rw [exDInf_mem_normalClosure_A_iff, dInfParityHom_r, ofAdd_eq_one]
  exact intCast_zmod2_eq_zero_iff_even (ZMod.cast k : ℤ)

/-- A reflection `sr k` belongs to `Subgroup.normalClosure exDInfA` iff `Even (ZMod.cast k : ℤ)`
(even number of `sr 1` occurrences). -/
theorem exDInf_sr_mem_normalClosure_A_iff (k : ZMod 0) :
    DihedralGroup.sr k ∈ Subgroup.normalClosure (exDInfA : Set (DihedralGroup 0)) ↔
      Even (ZMod.cast k : ℤ) := by
  rw [exDInf_mem_normalClosure_A_iff, dInfParityHom_sr, add_zero, ofAdd_eq_one]
  exact intCast_zmod2_eq_zero_iff_even (ZMod.cast k : ℤ)

/-- A rotation `r k` belongs to `Subgroup.normalClosure exDInfB` iff `Even (ZMod.cast k : ℤ)`
(even number of `sr 0` occurrences). -/
theorem exDInf_r_mem_normalClosure_B_iff (k : ZMod 0) :
    DihedralGroup.r k ∈ Subgroup.normalClosure (exDInfB : Set (DihedralGroup 0)) ↔
      Even (ZMod.cast k : ℤ) := by
  rw [exDInf_mem_normalClosure_B_iff, dInfParityHom_r, ofAdd_eq_one]
  exact intCast_zmod2_eq_zero_iff_even (ZMod.cast k : ℤ)

/-- A reflection `sr k` belongs to `Subgroup.normalClosure exDInfB` iff `Odd (ZMod.cast k : ℤ)`
(even number of `sr 0` occurrences, since `sr k = sr 0 * (sr 0 * sr 1) ^ k`). -/
theorem exDInf_sr_mem_normalClosure_B_iff (k : ZMod 0) :
    DihedralGroup.sr k ∈ Subgroup.normalClosure (exDInfB : Set (DihedralGroup 0)) ↔
      Odd (ZMod.cast k : ℤ) := by
  rw [exDInf_mem_normalClosure_B_iff, dInfParityHom_sr, ofAdd_eq_one]
  change ((ZMod.cast k : ℤ) : ZMod 2) + 1 = 0 ↔ Odd (ZMod.cast k : ℤ)
  have hiff : (((ZMod.cast k : ℤ) - 1 : ℤ) : ZMod 2) = 0 ↔
      ((ZMod.cast k : ℤ) : ZMod 2) + 1 = 0 := by
    rw [Int.cast_sub, Int.cast_one]
    have h11 : (-1 : ZMod 2) = 1 := by decide
    rw [sub_eq_add_neg, h11]
  rw [← hiff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩⟩

/-- The generating reflection subgroups `exDInfA` and `exDInfB` are mutually separated. -/
theorem exDInf_separated :
    IsSeparatedFrom exDInfA exDInfB ∧ IsSeparatedFrom exDInfB exDInfA := by
  constructor
  · rw [isSeparatedFrom_iff, eq_bot_iff]
    let φ₁ : ↥(exDInfA ⊔ exDInfB) →* Multiplicative (ZMod 2) :=
      (dInfParityHom 1).comp (exDInfA ⊔ exDInfB).subtype
    have hle : normalClosureOfIn exDInfB (exDInfA ⊔ exDInfB) ≤ φ₁.ker := by
      rw [normalClosureOfIn_le_iff]
      intro y hy
      have hyB : (y : DihedralGroup 0) ∈ zpowers (DihedralGroup.sr (1 : ZMod 0)) := by
        rw [← exDInfB_def]; exact hy
      rcases (mem_zpowers_of_mul_self_eq_one (DihedralGroup.sr_mul_self 1)).mp hyB with h1 | hg
      · rw [MonoidHom.mem_ker]; exact (Subtype.ext h1 : y = 1) ▸ map_one φ₁
      · rw [MonoidHom.mem_ker]; change dInfParityHom 1 y.1 = 1
        rw [hg, dInfParityHom_sr]; decide
    intro x ⟨hxA, hxNB⟩
    have hker : dInfParityHom 1 x.1 = 1 := hle hxNB
    have hxA' : (x : DihedralGroup 0) ∈ zpowers (DihedralGroup.sr (0 : ZMod 0)) := by
      rw [← exDInfA_def]; exact hxA
    rcases (mem_zpowers_of_mul_self_eq_one (DihedralGroup.sr_mul_self 0)).mp hxA' with h1 | hg
    · exact mem_bot.mpr (Subtype.ext h1)
    · exfalso; rw [hg, dInfParityHom_sr] at hker; revert hker; decide
  · rw [← inf_normalClosureOfIn_left_eq_bot_iff, eq_bot_iff]
    let φ₀ : ↥(exDInfA ⊔ exDInfB) →* Multiplicative (ZMod 2) :=
      (dInfParityHom 0).comp (exDInfA ⊔ exDInfB).subtype
    have hle : normalClosureOfIn exDInfA (exDInfA ⊔ exDInfB) ≤ φ₀.ker := by
      rw [normalClosureOfIn_le_iff]
      intro y hy
      have hyA : (y : DihedralGroup 0) ∈ zpowers (DihedralGroup.sr (0 : ZMod 0)) := by
        rw [← exDInfA_def]; exact hy
      rcases (mem_zpowers_of_mul_self_eq_one (DihedralGroup.sr_mul_self 0)).mp hyA with h1 | hg
      · rw [MonoidHom.mem_ker]; exact (Subtype.ext h1 : y = 1) ▸ map_one φ₀
      · rw [MonoidHom.mem_ker]; change dInfParityHom 0 y.1 = 1
        rw [hg, dInfParityHom_sr]; decide
    intro x ⟨hxB, hxNA⟩
    have hker : dInfParityHom 0 x.1 = 1 := hle hxNA
    have hxB' : (x : DihedralGroup 0) ∈ zpowers (DihedralGroup.sr (1 : ZMod 0)) := by
      rw [← exDInfB_def]; exact hxB
    rcases (mem_zpowers_of_mul_self_eq_one (DihedralGroup.sr_mul_self 1)).mp hxB' with h1 | hg
    · exact mem_bot.mpr (Subtype.ext h1)
    · exfalso; rw [hg, dInfParityHom_sr] at hker; revert hker; decide

/-- The reflection subgroups `exDInfA` and `exDInfB` of `DihedralGroup 0` are independent, deduced
from mutual separation (`exDInf_separated`) and endomorphism rigidity (`id` and `1` only). -/
theorem exDInf_isIndependent : IsIndependent exDInfA exDInfB := by
  refine (isIndependent_iff_separated_of_end_eq_id_or_one ?_ ?_).mpr exDInf_separated
  · intro α; revert α; rw [exDInfA_def]
    exact fun α ↦ (end_zpowers_eq_one_or_id (DihedralGroup.sr_mul_self 0) α).symm
  · intro β; revert β; rw [exDInfB_def]
    exact fun β ↦ (end_zpowers_eq_one_or_id (DihedralGroup.sr_mul_self 1) β).symm

/-- Neither `exDInfA` nor `exDInfB` is normal inside `exDInfA ⊔ exDInfB`. -/
theorem exDInf_not_normal_in_join :
    ¬ (exDInfA.subgroupOf (exDInfA ⊔ exDInfB)).Normal ∧
      ¬ (exDInfB.subgroupOf (exDInfA ⊔ exDInfB)).Normal := by
  let s0 : ↥(exDInfA ⊔ exDInfB) :=
    ⟨DihedralGroup.sr 0, mem_sup_left (by rw [exDInfA_def]; exact mem_zpowers _)⟩
  let s1 : ↥(exDInfA ⊔ exDInfB) :=
    ⟨DihedralGroup.sr 1, mem_sup_right (by rw [exDInfB_def]; exact mem_zpowers _)⟩
  constructor
  · intro hNA
    have hs0_mem : s0 ∈ exDInfA.subgroupOf (exDInfA ⊔ exDInfB) := by
      change (DihedralGroup.sr 0 : DihedralGroup 0) ∈ exDInfA
      rw [exDInfA_def]
      exact mem_zpowers _
    have hmem : s1 * s0 * s1⁻¹ ∈ exDInfA.subgroupOf (exDInfA ⊔ exDInfB) :=
      hNA.conj_mem s0 hs0_mem s1
    change (DihedralGroup.sr 1 : DihedralGroup 0) * DihedralGroup.sr 0 *
      (DihedralGroup.sr 1)⁻¹ ∈ exDInfA at hmem
    rw [exDInfA_def] at hmem
    have hval : (DihedralGroup.sr 1 : DihedralGroup 0) * DihedralGroup.sr 0 *
        (DihedralGroup.sr 1)⁻¹ = DihedralGroup.sr 2 := by
      simp
      norm_num
    rw [hval] at hmem
    rcases (mem_zpowers_of_mul_self_eq_one (DihedralGroup.sr_mul_self 0)).mp hmem with h1 | hg
    · simp [← DihedralGroup.r_zero] at h1
    · injection hg with h20
      exact absurd (show (2 : ℤ) = 0 from h20) (by omega)
  · intro hNB
    have hs1_mem : s1 ∈ exDInfB.subgroupOf (exDInfA ⊔ exDInfB) := by
      change (DihedralGroup.sr 1 : DihedralGroup 0) ∈ exDInfB
      rw [exDInfB_def]
      exact mem_zpowers _
    have hmem : s0 * s1 * s0⁻¹ ∈ exDInfB.subgroupOf (exDInfA ⊔ exDInfB) :=
      hNB.conj_mem s1 hs1_mem s0
    change (DihedralGroup.sr 0 : DihedralGroup 0) * DihedralGroup.sr 1 *
      (DihedralGroup.sr 0)⁻¹ ∈ exDInfB at hmem
    rw [exDInfB_def] at hmem
    have hval : (DihedralGroup.sr 0 : DihedralGroup 0) * DihedralGroup.sr 1 *
        (DihedralGroup.sr 0)⁻¹ = DihedralGroup.sr (-1) := by
      simp
    rw [hval] at hmem
    rcases (mem_zpowers_of_mul_self_eq_one (DihedralGroup.sr_mul_self 1)).mp hmem with h1 | hg
    · simp [← DihedralGroup.r_zero] at h1
    · injection hg with hm11
      exact absurd (show (-1 : ℤ) = 1 from hm11) (by omega)

end ExampleDInf

/-! ### Order-Divisibility Dependence Check in `Perm (Fin 3)` -/

section ExampleE2

/-- The subgroup of `Perm (Fin 3)` generated by `swap 0 1`. -/
def exE2A : Subgroup (Perm (Fin 3)) :=
  zpowers (swap (0 : Fin 3) 1)

/-- Explicit unfolding formula for `exE2A`. -/
theorem exE2A_def : exE2A = zpowers (swap (0 : Fin 3) 1) := by
  rfl

/-- The 3-cycle `swap 0 2 * swap 0 1` in `Perm (Fin 3)`. -/
def exE2GenB : Perm (Fin 3) :=
  swap (0 : Fin 3) 2 * swap 0 1

/-- Explicit unfolding formula for `exE2GenB`. -/
theorem exE2GenB_def : exE2GenB = swap (0 : Fin 3) 2 * swap 0 1 := by
  rfl

/-- The alternating subgroup of `Perm (Fin 3)` generated by the 3-cycle `exE2GenB`. -/
def exE2B : Subgroup (Perm (Fin 3)) :=
  zpowers exE2GenB

/-- Explicit unfolding formula for `exE2B`. -/
theorem exE2B_def : exE2B = zpowers exE2GenB := by
  rfl

/-- Non-commutativity and order calculation for `swap 0 1` and `exE2GenB`: their product equals
`swap 1 2` of order `2`, which is not divisible by `orderOf exE2GenB = 3`. -/
theorem exE2_order_check :
    swap (0 : Fin 3) 1 * exE2GenB ≠ exE2GenB * swap (0 : Fin 3) 1 ∧
      swap (0 : Fin 3) 1 * exE2GenB = swap (1 : Fin 3) 2 ∧
      orderOf exE2GenB = 3 ∧
      orderOf (swap (0 : Fin 3) 1 * exE2GenB) = 2 := by
  have hnc : swap (0 : Fin 3) 1 * exE2GenB ≠ exE2GenB * swap (0 : Fin 3) 1 := by
    rw [exE2GenB_def]; decide
  have hprod : swap (0 : Fin 3) 1 * exE2GenB = swap (1 : Fin 3) 2 := by
    rw [exE2GenB_def]; decide
  have hoB : orderOf exE2GenB = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply orderOf_eq_prime
    · rw [exE2GenB_def]; decide
    · rw [exE2GenB_def]; decide
  have hoAB : orderOf (swap (0 : Fin 3) 1 * exE2GenB) = 2 := by
    rw [hprod]
    apply orderOf_eq_prime <;> decide
  exact ⟨hnc, hprod, hoB, hoAB⟩

/-- The subgroups `exE2A` and `exE2B` of `Perm (Fin 3)` are not independent. -/
theorem exE2_not_isIndependent : ¬ IsIndependent exE2A exE2B := by
  intro hind
  rcases (isJoinCompatible_iff exE2A exE2B 1 (MonoidHom.id exE2B)).mp
      ((isIndependent_iff exE2A exE2B).mp hind 1 (MonoidHom.id exE2B)) with ⟨γ, hA, hB⟩
  let a : exE2A := ⟨swap 0 1, by rw [exE2A_def]; exact mem_zpowers _⟩
  let b : exE2B := ⟨exE2GenB, by rw [exE2B_def]; exact mem_zpowers _⟩
  let x : ↥(exE2A ⊔ exE2B) := inclusion le_sup_left a * inclusion le_sup_right b
  have hx2 : x ^ 2 = 1 := by
    apply Subtype.ext
    change (swap (0 : Fin 3) 1 * exE2GenB) ^ 2 = 1
    rw [exE2GenB_def]
    decide
  have hγa : γ (inclusion le_sup_left a) = 1 := by
    have h := DFunLike.congr_fun hA a
    simpa [MonoidHom.comp_apply] using h
  have hγb : γ (inclusion le_sup_right b) = inclusion le_sup_right b := by
    have h := DFunLike.congr_fun hB b
    simpa [MonoidHom.comp_apply] using h
  have hγx : γ x = inclusion le_sup_right b := by
    rw [map_mul, hγa, hγb, one_mul]
  have hb2 : (inclusion (le_sup_right : exE2B ≤ exE2A ⊔ exE2B) b) ^ 2 = 1 := by
    rw [← hγx, ← map_pow, hx2, map_one]
  have hb2' : exE2GenB ^ 2 = 1 := congrArg Subtype.val hb2
  rw [exE2GenB_def] at hb2'
  revert hb2'
  decide

end ExampleE2

/-! ### Conjugacy-Fusion Dependence Check in `Perm (Fin 4)` -/

section ExampleConj

/-- Klein-four-type subgroup of `Perm (Fin 4)` generated by the disjoint transpositions
`swap 0 1` and `swap 2 3`. -/
def exConjA : Subgroup (Perm (Fin 4)) :=
  closure {swap (0 : Fin 4) 1, swap (2 : Fin 4) 3}

/-- Explicit unfolding formula for `exConjA`. -/
theorem exConjA_def : exConjA = closure {swap (0 : Fin 4) 1, swap (2 : Fin 4) 3} := by
  rfl

/-- The 4-cycle `swap 0 3 * swap 0 2 * swap 0 1` in `Perm (Fin 4)`. -/
def exConjGenB : Perm (Fin 4) :=
  swap (0 : Fin 4) 3 * swap 0 2 * swap 0 1

/-- Explicit unfolding formula for `exConjGenB`. -/
theorem exConjGenB_def : exConjGenB = swap (0 : Fin 4) 3 * swap 0 2 * swap 0 1 := by
  rfl

/-- The cyclic order-4 subgroup of `Perm (Fin 4)` generated by `exConjGenB`. -/
def exConjB : Subgroup (Perm (Fin 4)) :=
  zpowers exConjGenB

/-- Explicit unfolding formula for `exConjB`. -/
theorem exConjB_def : exConjB = zpowers exConjGenB := by
  rfl

/-- The subgroups `exConjA` and `exConjB` generate the full symmetric group `Perm (Fin 4)`. -/
theorem exConj_sup_eq_top : exConjA ⊔ exConjB = ⊤ := by
  rw [eq_top_iff]
  have hs01 : swap (0 : Fin 4) 1 ∈ exConjA ⊔ exConjB :=
    mem_sup_left (by rw [exConjA_def]; exact subset_closure (Set.mem_insert _ _))
  have hs23 : swap (2 : Fin 4) 3 ∈ exConjA ⊔ exConjB :=
    mem_sup_left (by
      rw [exConjA_def]
      exact subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hb : exConjGenB ∈ exConjA ⊔ exConjB :=
    mem_sup_right (by rw [exConjB_def]; exact mem_zpowers _)
  have hs12 : swap (1 : Fin 4) 2 ∈ exConjA ⊔ exConjB := by
    have heq : swap (1 : Fin 4) 2 = exConjGenB * swap 0 1 * exConjGenB⁻¹ := by
      rw [exConjGenB_def]; decide
    exact heq ▸ mul_mem (mul_mem hb hs01) (inv_mem hb)
  have hs02 : swap (0 : Fin 4) 2 ∈ exConjA ⊔ exConjB := by
    have heq : swap (0 : Fin 4) 2 = swap 1 2 * swap 0 1 * swap 1 2 := by decide
    exact heq ▸ mul_mem (mul_mem hs12 hs01) hs12
  have hs13 : swap (1 : Fin 4) 3 ∈ exConjA ⊔ exConjB := by
    have heq : swap (1 : Fin 4) 3 = swap 2 3 * swap 1 2 * swap 2 3 := by decide
    exact heq ▸ mul_mem (mul_mem hs23 hs12) hs23
  have hs03 : swap (0 : Fin 4) 3 ∈ exConjA ⊔ exConjB := by
    have heq : swap (0 : Fin 4) 3 = swap 2 3 * swap 0 2 * swap 2 3 := by decide
    exact heq ▸ mul_mem (mul_mem hs23 hs02) hs23
  let S : Finset (Perm (Fin 4)) :=
    {swap 0 1, swap 1 2, swap 2 3, swap 0 2, swap 1 3, swap 0 3}
  have hSmem : ∀ τ ∈ S, τ ∈ exConjA ⊔ exConjB := by
    intro τ hτ
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs01
    · exact hs12
    · exact hs23
    · exact hs02
    · exact hs13
    · exact hs03
  have hswaps : ∀ x y : Fin 4, x ≠ y → swap x y ∈ S := by decide
  intro σ _
  refine Equiv.Perm.swap_induction_on σ (one_mem _) ?_
  intro f x y hxy hf
  exact mul_mem (hSmem _ (hswaps x y hxy)) hf

/-- The elements `swap 0 1` and `swap 2 3` of `exConjA` are not conjugate inside `exConjA`. -/
theorem exConj_not_isConj_in_A :
    ¬ IsConj
        (⟨swap 0 1, by rw [exConjA_def]; exact subset_closure (Set.mem_insert _ _)⟩ : exConjA)
        ⟨swap 2 3, by
          rw [exConjA_def]
          exact subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ := by
  have hcent : exConjA ≤ Subgroup.centralizer ({swap (2 : Fin 4) 3} : Set (Perm (Fin 4))) := by
    rw [exConjA_def, closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff.mp hg]
      decide
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff.mp hg]
  intro hconj
  rw [isConj_iff] at hconj
  rcases hconj with ⟨c, hc⟩
  have hval := congrArg Subtype.val hc
  change (c : Perm (Fin 4)) * swap 0 1 * ((c⁻¹ : exConjA) : Perm (Fin 4)) = swap 2 3 at hval
  have hcomm : swap (2 : Fin 4) 3 * (c : Perm (Fin 4)) =
      (c : Perm (Fin 4)) * swap 2 3 :=
    (Subgroup.mem_centralizer_iff.mp (hcent c.2)) (swap 2 3) rfl
  have hc1 : ((c⁻¹ : exConjA) : Perm (Fin 4)) * (c : Perm (Fin 4)) = 1 :=
    congrArg Subtype.val (inv_mul_cancel c)
  have h0123 : swap (0 : Fin 4) 1 = swap 2 3 := by
    calc
      swap (0 : Fin 4) 1 =
          ((c⁻¹ : exConjA) : Perm (Fin 4)) *
            ((c : Perm (Fin 4)) * swap 0 1 * ((c⁻¹ : exConjA) : Perm (Fin 4))) *
            (c : Perm (Fin 4)) := by
        rw [← mul_assoc, ← mul_assoc, hc1, one_mul, mul_assoc, hc1, mul_one]
      _ = ((c⁻¹ : exConjA) : Perm (Fin 4)) * (swap 2 3 * (c : Perm (Fin 4))) := by
        rw [hval, mul_assoc]
      _ = swap 2 3 := by
        rw [hcomm, ← mul_assoc, hc1, one_mul]
  revert h0123
  decide

/-- The inclusions of `swap 0 1` and `swap 2 3` from `exConjA` become conjugate inside
`↥(exConjA ⊔ exConjB)`. -/
theorem exConj_isConj_in_join :
    IsConj
      (inclusion (le_sup_left : exConjA ≤ exConjA ⊔ exConjB)
        ⟨swap 0 1, by rw [exConjA_def]; exact subset_closure (Set.mem_insert _ _)⟩)
      (inclusion (le_sup_left : exConjA ≤ exConjA ⊔ exConjB)
        ⟨swap 2 3, by
          rw [exConjA_def]
          exact subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩) := by
  let g : ↥(exConjA ⊔ exConjB) :=
    ⟨exConjGenB ^ 2, mem_sup_right (by rw [exConjB_def]; exact pow_mem (mem_zpowers _) 2)⟩
  refine isConj_iff.mpr ⟨g, ?_⟩
  apply Subtype.ext
  change exConjGenB ^ 2 * swap 0 1 * (exConjGenB ^ 2)⁻¹ = swap 2 3
  rw [exConjGenB_def]
  decide

/-- The subgroups `exConjA` and `exConjB` of `Perm (Fin 4)` are not independent. -/
theorem exConj_not_isIndependent : ¬ IsIndependent exConjA exConjB :=
  fun hind ↦ exConj_not_isConj_in_A (hind.isConj_left exConj_isConj_in_join)

end ExampleConj

end Papers.arxiv_2603_11309
