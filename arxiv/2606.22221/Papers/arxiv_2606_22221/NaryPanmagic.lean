module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "Panmagic
   permutations and N-ary groups", arXiv:2606.22221, https://arxiv.org/abs/2606.22221, DOI:
   https://doi.org/10.46787/pump.v8i.4862. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Subgroup.NarySubgroup
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2606_22221.Affine
public import Papers.arxiv_2606_22221.Examples
public import Papers.arxiv_2606_22221.Permutations
public import Papers.arxiv_2606_22221.PrimeArity

import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# N-ary Subgroups and Panmagic Permutations

Formalization of Section 7 ("N-ary subgroups") of Sergiy Koshkin and Jaeho Lee, "Panmagic
permutations and N-ary groups", arXiv:2606.22221, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22221.isNarySubgroup_three_inv_mem`,
  `Papers.arxiv_2606_22221.isNarySubgroup_iff_skew`,
  `Papers.arxiv_2606_22221.isClosedUnderNaryMul_two_of_one_mem`,
  `Papers.arxiv_2606_22221.isNarySubgroup_iff_exists_subgroup_of_one_mem`:
  ternary inverse closure via `a * a * a ^ (-3)`, Dörnte's skew-inverse equivalence for
  `3 ≤ N`, and binary subgroup characterizations via `1 ∈ C`.
* `Papers.arxiv_2606_22221.oddInt_isStrictlyAddNary_three`,
  `Papers.arxiv_2606_22221.isNarySubgroup_oddPerm`,
  `Papers.arxiv_2606_22221.isStrictlyNary_oddPerm`,
  `Papers.arxiv_2606_22221.postAssociate_oddPerm`,
  `Papers.arxiv_2606_22221.postCover_oddPerm`,
  `Papers.arxiv_2606_22221.oddPerm_zmod`, `Papers.arxiv_2606_22221.oddPerm_fin`:
  strictly ternary non-binary subgroups of odd integers in `ℤ` and odd permutations in `S_n`
  for all `2 ≤ n` (with Post associate `A_n = Equiv.Perm.sign.ker` and Post cover `⊤`).
* `Papers.arxiv_2606_22221.realUnitsComplexSubgroup`,
  `Papers.arxiv_2606_22221.postAssociate_imagUnitsComplex`,
  `Papers.arxiv_2606_22221.postCover_imagUnitsComplex_eq_closure`,
  `Papers.arxiv_2606_22221.coe_postCover_imagUnitsComplex`,
  `Papers.arxiv_2606_22221.normal_realUnitsComplexSubgroup_postCover`,
  `Papers.arxiv_2606_22221.imagPostCoverQuotientMulEquiv`:
  Post associate `ℝˣ`, Post cover `ℝˣ ∪ iℝˣ`, normality, and quotient isomorphism to
  `Multiplicative (ZMod 2)` for nonzero purely imaginary complex numbers in `ℂˣ`.
* `Papers.arxiv_2606_22221.psiFiveCoset_eq_leftCoset_linPerm_three`,
  `Papers.arxiv_2606_22221.inv_mem_psiFiveCoset`,
  `Papers.arxiv_2606_22221.psiSevenCoset_eq_leftCoset_linPerm_five`,
  `Papers.arxiv_2606_22221.psiSevenSqCoset_eq_leftCoset_linPerm_three`,
  `Papers.arxiv_2606_22221.inv_mem_psiSevenSqCoset_of_mem_psiSevenCoset`,
  `Papers.arxiv_2606_22221.inv_notMem_psiSevenCoset_of_mem_psiSevenCoset`,
  `Papers.arxiv_2606_22221.skew_inv_sq_mem_psiSevenCoset`,
  `Papers.arxiv_2606_22221.not_isNarySubgroup_three_linPerm_three_seven`,
  `Papers.arxiv_2606_22221.isStrictlyNary_four_linPerm_three_seven`,
  `Papers.arxiv_2606_22221.not_exists_isAffinePanmagicCoset_isNarySubgroup_three_seven`:
  linear-coset identifications, inversion/skew behavior for `n = 5` and `n = 7`, and the
  counterexample showing `π_3 D_7` is strictly `4`-ary rather than ternary.
* `Papers.arxiv_2606_22221.finite_isClosedUnderNaryMul_isNarySubgroup`,
  `Papers.arxiv_2606_22221.postCoset_isNarySubgroup`,
  `Papers.arxiv_2606_22221.isStrictlyNary_eq_orderOf_quotient_add_one`:
  the finite `N`-ary subgroup theorem, Post coset theorem for left and right cosets, and
  quotient-order strict arity formula.
* `Papers.arxiv_2606_22221.naryPanmagic_local`,
  `Papers.arxiv_2606_22221.naryPanmagic_global`,
  `Papers.arxiv_2606_22221.naryPanmagic_five`,
  `Papers.arxiv_2606_22221.naryPanmagic_thirteen_witness`:
  local and global `N`-ary group packaging in prime dimensions `5 ≤ p`, with `p = 5` and
  `p = 13` witnesses.

## Source correspondence

* Section 7, Definition 6 and foundations: `isNarySubgroup_two_iff`,
  `isNarySubgroup_three_inv_mem`, `isNarySubgroup_iff_skew`,
  `isClosedUnderNaryMul_two_of_one_mem`, `exists_subgroup_of_one_mem_of_isNarySubgroup`,
  `subgroup_isNarySubgroup`, `isNarySubgroup_iff_exists_subgroup_of_one_mem`.
* Section 7, concrete examples (`ℤ`, `S_n`, `ℂˣ`): `oddInt_isAddNarySubgroup_three`,
  `oddInt_isStrictlyAddNary_three`, `oddInt_not_exists_addSubgroup`, `isNarySubgroup_oddPerm`,
  `isStrictlyNary_oddPerm`, `not_exists_subgroup_oddPerm`, `postAssociate_oddPerm`,
  `postCover_oddPerm`, `oddPerm_zmod`, `oddPerm_fin`,
  `imagUnitsComplex_isNarySubgroup_three`, `imagUnitsComplex_isStrictlyNary_three`,
  `imagUnitsComplex_not_exists_subgroup`, `realUnitsComplexSubgroup`,
  `postAssociate_imagUnitsComplex`, `postCover_imagUnitsComplex_eq_closure`,
  `coe_postCover_imagUnitsComplex`, `normal_realUnitsComplexSubgroup_postCover`,
  `imagPostCoverQuotientMulEquiv`.
* Section 7, `n = 5` vs `n = 7` cosets and erratum witness:
  `psiFiveCoset_eq_leftCoset_linPerm_three`, `inv_mem_psiFiveCoset`,
  `psiSevenCoset_eq_leftCoset_linPerm_five`, `psiSevenSqCoset_eq_leftCoset_linPerm_three`,
  `inv_mem_psiSevenSqCoset_of_mem_psiSevenCoset`, `inv_notMem_psiSevenCoset_of_mem_psiSevenCoset`,
  `skew_inv_sq_mem_psiSevenCoset`, `not_isClosedUnderNaryMul_three_linPerm_three_seven`,
  `not_isNarySubgroup_three_linPerm_three_seven`, `isStrictlyNary_four_linPerm_three_seven`,
  `not_exists_isAffinePanmagicCoset_isNarySubgroup_three_seven`.
* Section 7, Theorem 7 (finite subsets) and Theorem 8 (Post coset theorem & quotient order):
  `finite_isClosedUnderNaryMul_isNarySubgroup`, `finite_postAssociate_exists_subgroup`,
  `leftCoset_eq_rightCoset_of_normal`, `postCoset_isNarySubgroup`,
  `isStrictlyNary_eq_orderOf_quotient_add_one`.
* Section 7, Theorem 9 and witnesses: `naryPanmagic_local`, `naryPanmagic_global`,
  `naryPanmagic_global_of_ne`, `naryPanmagic_five`, `naryPanmagic_thirteen_witness`.

## Formalization Notes

* In Section 7 of `arXiv:2606.22221`, the paragraph discussing `n = 7` writes that the inverses
  of elements of `ψ D_7 = π_5 D_7` belong to "the other ternary panmagic coset `π_3 D_7`".
  While `σ⁻¹ ∈ π_3 D_7` (`= psiSevenSqCoset`) holds for every `σ ∈ ψ D_7`, the coset `π_3 D_7`
  is strictly `4`-ary rather than ternary (`isStrictlyNary_four_linPerm_three_seven`,
  `not_isClosedUnderNaryMul_three_linPerm_three_seven`,
  `not_isNarySubgroup_three_linPerm_three_seven`); in fact, no affine panmagic coset of `D_7`
  is a `3`-ary subgroup (`not_exists_isAffinePanmagicCoset_isNarySubgroup_three_seven`, since
  `7` is not of the form `4 * k + 1`).
-/

public section

namespace Papers.arxiv_2606_22221

open Equiv
open scoped Pointwise

/-! ### 1. N-ary Subgroups, Skew Equivalence, Binary Collapse, and Ternary Inverses -/

section Foundations

variable {G : Type*} [Group G] {C : Set G} {N : ℕ}

/-- A nonempty subset `C ⊆ G` is a `2`-ary subgroup if and only if it is the carrier of an
ordinary (binary) subgroup of `G`. -/
theorem isNarySubgroup_two_iff (hne : C.Nonempty) :
    C.IsNarySubgroup 2 ↔ ∃ H : Subgroup G, (H : Set G) = C :=
  Set.isNarySubgroup_two_iff hne

/-- Every `3`-ary (ternary) subgroup of a group is closed under taking inverses, because
`a⁻¹ = a * a * a ^ (-3)` is a triple product of elements of `C`. -/
theorem isNarySubgroup_three_inv_mem (hC : C.IsNarySubgroup 3) {a : G} (ha : a ∈ C) :
    a⁻¹ ∈ C := by
  have hneg3 : a ^ (-3 : ℤ) ∈ C := by
    simpa using hC.2 a ha
  have hmem : ∀ x ∈ [a, a, a ^ (-3 : ℤ)], x ∈ C := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hprod := hC.1 [a, a, a ^ (-3 : ℤ)] rfl hmem
  have heq : [a, a, a ^ (-3 : ℤ)].prod = a⁻¹ := by
    simp only [List.prod_cons, List.prod_nil, mul_one]
    calc a * (a * a ^ (-3 : ℤ)) = a ^ (1 : ℤ) * (a ^ (1 : ℤ) * a ^ (-3 : ℤ)) := by
          rw [zpow_one]
      _ = a ^ (1 + (1 + (-3 : ℤ))) := by
          rw [← zpow_add, ← zpow_add]
      _ = a⁻¹ := by
          norm_num
  rwa [← heq]

/-- For `3 ≤ N`, a subset `C ⊆ G` is an `N`-ary subgroup if and only if it is closed under
`N`-ary multiplication and under Dörnte's skew inverse `a ↦ a ^ (2 - N)`. -/
theorem isNarySubgroup_iff_skew (hN : 3 ≤ N) :
    C.IsNarySubgroup N ↔ C.IsClosedUnderNaryMul N ∧ ∀ a ∈ C, a ^ (2 - (N : ℤ)) ∈ C :=
  Set.isNarySubgroup_iff_skew hN

/-- If `2 ≤ N`, `(1 : G) ∈ C`, and `C` is an `N`-ary subgroup of `G`, then `C` is closed under
binary multiplication (by padding binary products with `N - 2` copies of `1`). -/
theorem isClosedUnderNaryMul_two_of_one_mem (hN : 2 ≤ N) (h1 : (1 : G) ∈ C)
    (hC : C.IsNarySubgroup N) : C.IsClosedUnderNaryMul 2 :=
  hC.1.two_of_one_mem hN h1

/-- If `2 ≤ N`, `(1 : G) ∈ C`, and `C` is an `N`-ary subgroup of `G`, then `C` is the carrier
of an ordinary (binary) subgroup of `G`. -/
theorem exists_subgroup_of_one_mem_of_isNarySubgroup (hN : 2 ≤ N) (h1 : (1 : G) ∈ C)
    (hC : C.IsNarySubgroup N) : ∃ H : Subgroup G, (H : Set G) = C :=
  Set.exists_subgroup_of_one_mem_of_isNarySubgroup hN h1 hC

/-- Every binary subgroup `H : Subgroup G` is an `N`-ary subgroup for every `N : ℕ`. -/
theorem subgroup_isNarySubgroup (H : Subgroup G) (N : ℕ) : (H : Set G).IsNarySubgroup N :=
  H.isNarySubgroup N

/-- For `2 ≤ N` and `(1 : G) ∈ C`, `C` is an `N`-ary subgroup if and only if `C` is the carrier
of an ordinary binary subgroup of `G`. -/
theorem isNarySubgroup_iff_exists_subgroup_of_one_mem (hN : 2 ≤ N) (h1 : (1 : G) ∈ C) :
    C.IsNarySubgroup N ↔ ∃ H : Subgroup G, (H : Set G) = C := by
  refine ⟨Set.exists_subgroup_of_one_mem_of_isNarySubgroup hN h1, ?_⟩
  rintro ⟨H, rfl⟩
  exact H.isNarySubgroup N

end Foundations

/-! ### 2. Concrete Ternary Subgroup Examples (`ℤ`, `S_n`, and `ℂˣ`) -/

section ConcreteExamples

/-- The odd integers `{n : ℤ | Odd n}` form a `3`-ary additive subgroup of `ℤ`. -/
theorem oddInt_isAddNarySubgroup_three : ({n : ℤ | Odd n} : Set ℤ).IsAddNarySubgroup 3 :=
  Set.isAddNarySubgroup_odd_int

/-- The odd integers `{n : ℤ | Odd n}` form a strictly `3`-ary additive subgroup of `ℤ`. -/
theorem oddInt_isStrictlyAddNary_three : ({n : ℤ | Odd n} : Set ℤ).IsStrictlyAddNary 3 :=
  Set.isStrictlyAddNary_odd_int

/-- The odd integers `{n : ℤ | Odd n}` are not the carrier of any binary `AddSubgroup ℤ`. -/
theorem oddInt_not_exists_addSubgroup :
    ¬ ∃ H : AddSubgroup ℤ, (H : Set ℤ) = {n : ℤ | Odd n} :=
  Set.not_exists_addSubgroup_odd_int

/-- The set of odd permutations in `Equiv.Perm α` is a `3`-ary subgroup. -/
theorem isNarySubgroup_oddPerm {α : Type*} [Fintype α] [DecidableEq α] :
    ({σ : Equiv.Perm α | Equiv.Perm.sign σ = -1} : Set (Equiv.Perm α)).IsNarySubgroup 3 := by
  refine ⟨fun l hl hmem ↦ ?_, fun σ hσ ↦ ?_⟩
  · rw [List.length_eq_three] at hl
    obtain ⟨a, b, c, rfl⟩ := hl
    simp only [Set.mem_ofPred_eq, List.prod_cons, List.prod_nil, mul_one, map_mul]
    rw [hmem a (by simp), hmem b (by simp), hmem c (by simp)]
    decide
  · change Equiv.Perm.sign (σ ^ (3 - 2 * (3 : ℤ))) = -1
    rw [map_zpow, hσ]
    decide

/-- When `2 ≤ Fintype.card α`, the set of odd permutations in `Equiv.Perm α` is strictly
`3`-ary. -/
theorem isStrictlyNary_oddPerm {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) :
    ({σ : Equiv.Perm α | Equiv.Perm.sign σ = -1} : Set (Equiv.Perm α)).IsStrictlyNary 3 := by
  refine ⟨by omega, isNarySubgroup_oddPerm.1, fun N' hN' hlt hmul' ↦ ?_⟩
  have hN2 : N' = 2 := by omega
  subst hN2
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
  let s : Equiv.Perm α := Equiv.swap x y
  have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hxy
  have hsq : Equiv.Perm.sign (s * s) = -1 :=
    (Set.isClosedUnderNaryMul_two_iff _).mp hmul' s hs s hs
  rw [map_mul, hs] at hsq
  exact absurd hsq (by decide)

/-- The set of odd permutations in `Equiv.Perm α` is not a binary subgroup. -/
theorem not_exists_subgroup_oddPerm {α : Type*} [Fintype α] [DecidableEq α] :
    ¬ ∃ H : Subgroup (Equiv.Perm α),
      (H : Set (Equiv.Perm α)) = {σ : Equiv.Perm α | Equiv.Perm.sign σ = -1} := by
  rintro ⟨H, hH⟩
  have h1 : (1 : Equiv.Perm α) ∈ (H : Set (Equiv.Perm α)) := H.one_mem
  rw [hH] at h1
  change Equiv.Perm.sign (1 : Equiv.Perm α) = -1 at h1
  rw [Equiv.Perm.sign_one] at h1
  exact absurd h1 (by decide)

/-- When `2 ≤ Fintype.card α`, the Post associate of odd permutations in `Equiv.Perm α` at arity
`3` is the alternating group `Equiv.Perm.sign.ker`. -/
theorem postAssociate_oddPerm {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) :
    ({σ : Equiv.Perm α | Equiv.Perm.sign σ = -1} : Set (Equiv.Perm α)).postAssociate 3 =
      ((Equiv.Perm.sign : Equiv.Perm α →* ℤˣ).ker : Set (Equiv.Perm α)) := by
  ext σ
  rw [Set.mem_postAssociate_iff, show (3 - 1 : ℕ) = 2 by rfl, Set.mem_naryPow_iff,
    SetLike.mem_coe, MonoidHom.mem_ker]
  constructor
  · rintro ⟨l, hl, hmem, rfl⟩
    rw [List.length_eq_two] at hl
    obtain ⟨a, b, rfl⟩ := hl
    simp only [List.prod_cons, List.prod_nil, mul_one, map_mul]
    rw [hmem a (by simp), hmem b (by simp)]
    decide
  · intro hσ
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
    let s : Equiv.Perm α := Equiv.swap x y
    have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hxy
    have hsσ : Equiv.Perm.sign (s * σ) = -1 := by
      rw [map_mul, hs, hσ, mul_one]
    refine ⟨[s, s * σ], rfl, ?_, ?_⟩
    · intro τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl <;> assumption
    · simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, s, Equiv.swap_mul_self,
        one_mul]

/-- When `2 ≤ Fintype.card α`, the Post cover of odd permutations in `Equiv.Perm α` is the
entire symmetric group `⊤`. -/
theorem postCover_oddPerm {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) :
    Set.postCover ({σ : Equiv.Perm α | Equiv.Perm.sign σ = -1} : Set (Equiv.Perm α)) = ⊤ := by
  let C : Set (Equiv.Perm α) := {σ : Equiv.Perm α | Equiv.Perm.sign σ = -1}
  rw [eq_top_iff]
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg1
  · obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
    let s : Equiv.Perm α := Equiv.swap x y
    have hs : s ∈ C := Equiv.Perm.sign_swap hxy
    have hsσ : s * σ ∈ C := by
      change Equiv.Perm.sign (s * σ) = -1
      rw [map_mul, Equiv.Perm.sign_swap hxy, h1, mul_one]
    have hmul : s * (s * σ) ∈ Set.postCover C :=
      (Set.postCover C).mul_mem (Set.subset_postCover C hs) (Set.subset_postCover C hsσ)
    simpa [s, ← mul_assoc, Equiv.swap_mul_self] using hmul
  · exact Set.subset_postCover C hneg1

/-- Specialization of odd-permutation ternary subgroup properties to `Equiv.Perm (ZMod n)` for
all `2 ≤ n` (`[NeZero n]`). -/
theorem oddPerm_zmod {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    let C : Set (Equiv.Perm (ZMod n)) := {σ | Equiv.Perm.sign σ = -1}
    C.IsNarySubgroup 3 ∧ C.IsStrictlyNary 3 ∧
      (¬ ∃ H : Subgroup (Equiv.Perm (ZMod n)), (H : Set (Equiv.Perm (ZMod n))) = C) ∧
      C.postAssociate 3 =
        ((Equiv.Perm.sign : Equiv.Perm (ZMod n) →* ℤˣ).ker : Set (Equiv.Perm (ZMod n))) ∧
      Set.postCover C = ⊤ := by
  have hcard : 2 ≤ Fintype.card (ZMod n) := by simpa [ZMod.card] using hn
  exact ⟨isNarySubgroup_oddPerm, isStrictlyNary_oddPerm hcard, not_exists_subgroup_oddPerm,
    postAssociate_oddPerm hcard, postCover_oddPerm hcard⟩

/-- Specialization of odd-permutation ternary subgroup properties to `Equiv.Perm (Fin n)` for
all `2 ≤ n`. -/
theorem oddPerm_fin {n : ℕ} (hn : 2 ≤ n) :
    let C : Set (Equiv.Perm (Fin n)) := {σ | Equiv.Perm.sign σ = -1}
    C.IsNarySubgroup 3 ∧ C.IsStrictlyNary 3 ∧
      (¬ ∃ H : Subgroup (Equiv.Perm (Fin n)), (H : Set (Equiv.Perm (Fin n))) = C) ∧
      C.postAssociate 3 =
        ((Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ).ker : Set (Equiv.Perm (Fin n))) ∧
      Set.postCover C = ⊤ := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  exact ⟨isNarySubgroup_oddPerm, isStrictlyNary_oddPerm hcard, not_exists_subgroup_oddPerm,
    postAssociate_oddPerm hcard, postCover_oddPerm hcard⟩

/-- Nonzero purely imaginary complex numbers form a `3`-ary subgroup of `ℂˣ`. -/
theorem imagUnitsComplex_isNarySubgroup_three :
    ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ).IsNarySubgroup 3 :=
  Set.isNarySubgroup_unitsComplex_re_eq_zero

/-- Nonzero purely imaginary complex numbers form a strictly `3`-ary subgroup of `ℂˣ`. -/
theorem imagUnitsComplex_isStrictlyNary_three :
    ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ).IsStrictlyNary 3 :=
  Set.isStrictlyNary_unitsComplex_re_eq_zero

/-- Nonzero purely imaginary complex numbers are not the carrier of any binary `Subgroup ℂˣ`. -/
theorem imagUnitsComplex_not_exists_subgroup :
    ¬ ∃ H : Subgroup ℂˣ, (H : Set ℂˣ) = {z : ℂˣ | (z : ℂ).re = 0} := by
  rintro ⟨H, hH⟩
  have h1 : (1 : ℂˣ) ∈ (H : Set ℂˣ) := H.one_mem
  rw [hH] at h1
  change ((1 : ℂˣ) : ℂ).re = 0 at h1
  simp at h1

/-- The subgroup `ℝˣ` of nonzero real numbers embedded inside `ℂˣ`. -/
@[expose] def realUnitsComplexSubgroup : Subgroup ℂˣ :=
  (Units.map Complex.ofRealHom.toMonoidHom).range

/-- Definitional formula for `realUnitsComplexSubgroup`. -/
theorem realUnitsComplexSubgroup_def :
    realUnitsComplexSubgroup = (Units.map Complex.ofRealHom.toMonoidHom).range :=
  rfl

/-- A unit `z : ℂˣ` lies in `realUnitsComplexSubgroup` if and only if `(z : ℂ).im = 0`. -/
@[simp, grind =]
theorem mem_realUnitsComplexSubgroup_iff {z : ℂˣ} :
    z ∈ realUnitsComplexSubgroup ↔ (z : ℂ).im = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro hz
    have hre : (z : ℂ).re ≠ 0 := by
      intro h0
      apply z.ne_zero
      exact Complex.ext h0 hz
    refine ⟨Units.mk0 (z : ℂ).re hre, Units.ext ?_⟩
    exact Complex.ext rfl hz.symm

/-- Carrier of `realUnitsComplexSubgroup` as a subset of `ℂˣ`. -/
theorem coe_realUnitsComplexSubgroup :
    (realUnitsComplexSubgroup : Set ℂˣ) = {z : ℂˣ | (z : ℂ).im = 0} := by
  ext z
  exact mem_realUnitsComplexSubgroup_iff

/-- Nonzero purely imaginary complex numbers form the coset `i * ℝˣ` of
`realUnitsComplexSubgroup`. -/
theorem imagUnitsComplex_eq_leftCoset_I :
    ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ) =
      (fun h : ℂˣ ↦ Units.mk0 Complex.I Complex.I_ne_zero * h) ''
        (realUnitsComplexSubgroup : Set ℂˣ) := by
  let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, mem_realUnitsComplexSubgroup_iff]
  constructor
  · intro hz
    refine ⟨i⁻¹ * z, ?_, mul_inv_cancel_left i z⟩
    have hire : (i⁻¹ : ℂˣ) = Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero) := by
      ext
      simp [i]
    rw [hire, Units.val_mul, Units.val_mk0, Complex.mul_im]
    simp [hz]
  · rintro ⟨h, hh, rfl⟩
    simp [hh]

/-- The Post associate of `{z : ℂˣ | (z : ℂ).re = 0}` at arity `3` equals
`realUnitsComplexSubgroup`. -/
theorem postAssociate_imagUnitsComplex :
    ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ).postAssociate 3 =
      (realUnitsComplexSubgroup : Set ℂˣ) := by
  ext z
  rw [Set.mem_postAssociate_iff, show (3 - 1 : ℕ) = 2 by rfl, Set.mem_naryPow_iff,
    SetLike.mem_coe, mem_realUnitsComplexSubgroup_iff]
  constructor
  · rintro ⟨l, hl, hmem, rfl⟩
    rw [List.length_eq_two] at hl
    obtain ⟨u, v, rfl⟩ := hl
    have hu : (u : ℂ).re = 0 := hmem u (by simp)
    have hv : (v : ℂ).re = 0 := hmem v (by simp)
    simp [Complex.mul_im, hu, hv]
  · intro hz
    let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    have hire : (i : ℂ).re = 0 := Complex.I_re
    have hiinv_re : ((i⁻¹ * z : ℂˣ) : ℂ).re = 0 := by
      have hiinv : (i⁻¹ : ℂˣ) = Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero) := by
        ext
        simp [i]
      rw [hiinv, Units.val_mul, Units.val_mk0, Complex.mul_re]
      simp [hz]
    refine ⟨[i, i⁻¹ * z], rfl, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
    · simp

/-- The Post cover of `{z : ℂˣ | (z : ℂ).re = 0}` equals the subgroup generated by `i` and
`realUnitsComplexSubgroup`. -/
theorem postCover_imagUnitsComplex_eq_closure :
    Set.postCover ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ) =
      Subgroup.closure
        (insert (Units.mk0 Complex.I Complex.I_ne_zero) (realUnitsComplexSubgroup : Set ℂˣ)) := by
  let C : Set ℂˣ := {z : ℂˣ | (z : ℂ).re = 0}
  apply le_antisymm
  · rw [Set.postCover_le_iff]
    intro z hz
    change z ∈ ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ) at hz
    rw [imagUnitsComplex_eq_leftCoset_I] at hz
    obtain ⟨h, hh, rfl⟩ := hz
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ hh))
  · rw [Subgroup.closure_le]
    rintro z (rfl | hz)
    · exact Set.subset_postCover C Complex.I_re
    · have hmem : z ∈ C.postAssociate 3 := by
        rwa [postAssociate_imagUnitsComplex]
      rw [Set.mem_postAssociate_iff, Set.mem_naryPow_iff] at hmem
      obtain ⟨l, _, hml, rfl⟩ := hmem
      exact (Set.postCover C).list_prod_mem fun a ha ↦ Set.subset_postCover C (hml a ha)

/-- The Post cover of `{z : ℂˣ | (z : ℂ).re = 0}` has carrier
`{z : ℂˣ | (z : ℂ).im = 0} ∪ {z : ℂˣ | (z : ℂ).re = 0}`. -/
theorem coe_postCover_imagUnitsComplex :
    (Set.postCover ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ) : Set ℂˣ) =
      {z : ℂˣ | (z : ℂ).im = 0} ∪ {z : ℂˣ | (z : ℂ).re = 0} := by
  let U : Set ℂˣ := {z : ℂˣ | (z : ℂ).im = 0} ∪ {z : ℂˣ | (z : ℂ).re = 0}
  have hmul : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U := by
    rintro a (ha | ha) b (hb | hb)
    · refine Or.inl ?_
      change ((a * b : ℂˣ) : ℂ).im = 0
      rw [Units.val_mul, Complex.mul_im, show (a : ℂ).im = 0 from ha, show (b : ℂ).im = 0 from hb]
      ring
    · refine Or.inr ?_
      change ((a * b : ℂˣ) : ℂ).re = 0
      rw [Units.val_mul, Complex.mul_re, show (a : ℂ).im = 0 from ha, show (b : ℂ).re = 0 from hb]
      ring
    · refine Or.inr ?_
      change ((a * b : ℂˣ) : ℂ).re = 0
      rw [Units.val_mul, Complex.mul_re, show (a : ℂ).re = 0 from ha, show (b : ℂ).im = 0 from hb]
      ring
    · refine Or.inl ?_
      change ((a * b : ℂˣ) : ℂ).im = 0
      rw [Units.val_mul, Complex.mul_im, show (a : ℂ).re = 0 from ha, show (b : ℂ).re = 0 from hb]
      ring
  have hinv : ∀ a ∈ U, a⁻¹ ∈ U := by
    rintro a (ha | ha)
    · refine Or.inl ?_
      change ((a⁻¹ : ℂˣ) : ℂ).im = 0
      rw [Units.val_inv_eq_inv_val, Complex.inv_im, show (a : ℂ).im = 0 from ha]
      ring
    · refine Or.inr ?_
      change ((a⁻¹ : ℂˣ) : ℂ).re = 0
      rw [Units.val_inv_eq_inv_val, Complex.inv_re, show (a : ℂ).re = 0 from ha]
      ring
  let H : Subgroup ℂˣ :=
    { carrier := U, one_mem' := Or.inl (by simp), mul_mem' := fun ha hb ↦ hmul _ ha _ hb,
      inv_mem' := fun ha ↦ hinv _ ha }
  have hcov : Set.postCover ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ) = H := by
    apply le_antisymm
    · rw [Set.postCover_le_iff]
      exact Set.subset_union_right
    · rintro z (hz | hz)
      · have hpa : z ∈ ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ).postAssociate 3 := by
          rw [postAssociate_imagUnitsComplex, SetLike.mem_coe, mem_realUnitsComplexSubgroup_iff]
          exact hz
        rw [Set.mem_postAssociate_iff, Set.mem_naryPow_iff] at hpa
        obtain ⟨l, _, hml, rfl⟩ := hpa
        exact (Set.postCover _).list_prod_mem fun a ha ↦ Set.subset_postCover _ (hml a ha)
      · exact Set.subset_postCover _ hz
  exact congrArg SetLike.coe hcov

/-- `realUnitsComplexSubgroup` is contained in the Post cover of `{z : ℂˣ | (z : ℂ).re = 0}`. -/
theorem realUnitsComplexSubgroup_le_postCover :
    realUnitsComplexSubgroup ≤ Set.postCover ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ) := by
  intro z hz
  change z ∈ (Set.postCover ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ) : Set ℂˣ)
  rw [coe_postCover_imagUnitsComplex]
  exact Or.inl (mem_realUnitsComplexSubgroup_iff.mp hz)

/-- Normality of `realUnitsComplexSubgroup` inside the Post cover of `{z : ℂˣ | (z : ℂ).re = 0}`
as a typeclass instance. -/
instance instNormalRealUnitsComplexSubgroupOfPostCover :
    (realUnitsComplexSubgroup.subgroupOf
      (Set.postCover ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ))).Normal :=
  imagUnitsComplex_isNarySubgroup_three.normal_postAssociate_subgroupOf_postCover (by omega)
    postAssociate_imagUnitsComplex.symm

/-- `realUnitsComplexSubgroup` is normal in the Post cover of `{z : ℂˣ | (z : ℂ).re = 0}`. -/
theorem normal_realUnitsComplexSubgroup_postCover :
    (realUnitsComplexSubgroup.subgroupOf
      (Set.postCover ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ))).Normal :=
  instNormalRealUnitsComplexSubgroupOfPostCover

private noncomputable def imagPostCoverSignHom :
    Set.postCover ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ) →* Multiplicative (ZMod 2) where
  toFun z :=
    if (z.1 : ℂ).im = 0 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' u v := by
    classical
    have hu : (u.1 : ℂ).im = 0 ∨ (u.1 : ℂ).re = 0 := by
      have h := SetLike.mem_coe.mpr u.2
      rwa [coe_postCover_imagUnitsComplex] at h
    have hv : (v.1 : ℂ).im = 0 ∨ (v.1 : ℂ).re = 0 := by
      have h := SetLike.mem_coe.mpr v.2
      rwa [coe_postCover_imagUnitsComplex] at h
    have him_mul : ((u * v).1 : ℂ).im =
        (u.1 : ℂ).re * (v.1 : ℂ).im + (u.1 : ℂ).im * (v.1 : ℂ).re := by
      rw [Subgroup.coe_mul, Units.val_mul, Complex.mul_im]
    rcases hu with huim | hure <;> rcases hv with hvim | hvre
    · have huv : ((u * v).1 : ℂ).im = 0 := by
        rw [him_mul, huim, hvim]
        ring
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv h),
        ite_eq_left_iff.mpr (fun h ↦ absurd huim h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hvim h)]
      decide
    · have hure_ne : (u.1 : ℂ).re ≠ 0 := fun h0 ↦ u.1.ne_zero (Complex.ext h0 huim)
      have hvim_ne : (v.1 : ℂ).im ≠ 0 := fun h0 ↦ v.1.ne_zero (Complex.ext hvre h0)
      have huv : ((u * v).1 : ℂ).im ≠ 0 := by
        rw [him_mul, huim, zero_mul, add_zero]
        exact mul_ne_zero hure_ne hvim_ne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv),
        ite_eq_left_iff.mpr (fun h ↦ absurd huim h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hvim_ne)]
      decide
    · have huim_ne : (u.1 : ℂ).im ≠ 0 := fun h0 ↦ u.1.ne_zero (Complex.ext hure h0)
      have hvre_ne : (v.1 : ℂ).re ≠ 0 := fun h0 ↦ v.1.ne_zero (Complex.ext h0 hvim)
      have huv : ((u * v).1 : ℂ).im ≠ 0 := by
        rw [him_mul, hvim, mul_zero, zero_add]
        exact mul_ne_zero huim_ne hvre_ne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv),
        ite_eq_right_iff.mpr (fun h ↦ absurd h huim_ne),
        ite_eq_left_iff.mpr (fun h ↦ absurd hvim h)]
      decide
    · have huim_ne : (u.1 : ℂ).im ≠ 0 := fun h0 ↦ u.1.ne_zero (Complex.ext hure h0)
      have hvim_ne : (v.1 : ℂ).im ≠ 0 := fun h0 ↦ v.1.ne_zero (Complex.ext hvre h0)
      have huv : ((u * v).1 : ℂ).im = 0 := by
        rw [him_mul, hure, hvre]
        ring
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h huim_ne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hvim_ne)]
      decide

private lemma imagPostCoverSignHom_ker :
    imagPostCoverSignHom.ker =
      realUnitsComplexSubgroup.subgroupOf
        (Set.postCover ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ)) := by
  classical
  ext z
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_realUnitsComplexSubgroup_iff]
  change (if (z.1 : ℂ).im = 0 then Multiplicative.ofAdd (0 : ZMod 2) else Multiplicative.ofAdd 1) =
    Multiplicative.ofAdd 0 ↔ _
  by_cases hz : (z.1 : ℂ).im = 0
  · simp [hz]
  · simp [hz]

private lemma imagPostCoverSignHom_surjective :
    Function.Surjective imagPostCoverSignHom := by
  classical
  intro y
  have hy : y.toAdd = 0 ∨ y.toAdd = 1 := by
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact hz y.toAdd
  rcases hy with h0 | h1
  · refine ⟨1, ?_⟩
    rw [map_one]
    exact congrArg Multiplicative.ofAdd h0.symm
  · refine ⟨⟨Units.mk0 Complex.I Complex.I_ne_zero, Set.subset_postCover _ Complex.I_re⟩, ?_⟩
    have him : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ).im ≠ 0 := by simp
    change (if ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ).im = 0 then
      Multiplicative.ofAdd (0 : ZMod 2) else Multiplicative.ofAdd 1) = y
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h him)]
    exact congrArg Multiplicative.ofAdd h1.symm

/-- Quotient isomorphism `(Set.postCover {z : ℂˣ | z.re = 0}) ⧸ ℝˣ ≃* Multiplicative (ZMod 2)`
mapping the coset of `i` to `Multiplicative.ofAdd 1`. -/
noncomputable def imagPostCoverQuotientMulEquiv :
    (Set.postCover ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ) ⧸
      realUnitsComplexSubgroup.subgroupOf
        (Set.postCover ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ))) ≃*
      Multiplicative (ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq imagPostCoverSignHom_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective imagPostCoverSignHom
      imagPostCoverSignHom_surjective)

/-- Image of the coset of `i` under `imagPostCoverQuotientMulEquiv`. -/
theorem imagPostCoverQuotientMulEquiv_mk_I :
    imagPostCoverQuotientMulEquiv
        (QuotientGroup.mk'
          (realUnitsComplexSubgroup.subgroupOf
            (Set.postCover ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ)))
          ⟨Units.mk0 Complex.I Complex.I_ne_zero, Set.subset_postCover _ Complex.I_re⟩) =
      Multiplicative.ofAdd 1 := by
  classical
  dsimp only [imagPostCoverQuotientMulEquiv]
  rw [MulEquiv.trans_apply, QuotientGroup.mk'_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  change imagPostCoverSignHom
    ⟨Units.mk0 Complex.I Complex.I_ne_zero, Set.subset_postCover _ Complex.I_re⟩ =
    Multiplicative.ofAdd 1
  have him : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ).im ≠ 0 := by simp
  change (if ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ).im = 0 then
    Multiplicative.ofAdd (0 : ZMod 2) else Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h him)

end ConcreteExamples

/-! ### 3. Dimensions `n = 5` and `n = 7` and the `π_3 D_7` Erratum Witness -/

section DimFiveAndSeven

private lemma leftCoset_mul_leftCoset_mem_dihedral_eq {n : ℕ} {a b : Equiv.Perm (ZMod n)}
    (hb : b ∈ dihedralPermSubgroup n) :
    (fun δ ↦ (a * b) * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) =
      (fun δ ↦ a * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  ext σ
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨b * δ, mul_mem hb hδ, mul_assoc a b δ⟩
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨b⁻¹ * δ, mul_mem (inv_mem hb) hδ, by rw [mul_assoc, mul_inv_cancel_left]⟩

/-- In `S₅`, `psiFiveCoset` equals the linear coset `π_3 D_5`. -/
theorem psiFiveCoset_eq_leftCoset_linPerm_three :
    psiFiveCoset =
      (fun δ ↦ linPerm (ZMod.unitOfCoprime 3 (by decide) : (ZMod 5)ˣ) * δ) ''
        (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) := by
  have hpsi : psiFive = affPerm (ZMod.unitOfCoprime 3 (by decide) : (ZMod 5)ˣ) 3 := by
    ext i
    fin_cases i <;> decide
  rw [psiFiveCoset_def, hpsi]
  exact leftCoset_dihedral_affPerm (ZMod.unitOfCoprime 3 (by decide) : (ZMod 5)ˣ) 3

/-- Every element of `psiFiveCoset` has its inverse in `psiFiveCoset`. -/
theorem inv_mem_psiFiveCoset {σ : Equiv.Perm (ZMod 5)} (hσ : σ ∈ psiFiveCoset) :
    σ⁻¹ ∈ psiFiveCoset :=
  isNarySubgroup_three_inv_mem isNarySubgroup_psiFiveCoset hσ

/-- In `S₇`, `psiSevenCoset` equals the linear coset `π_5 D_7`. -/
theorem psiSevenCoset_eq_leftCoset_linPerm_five :
    psiSevenCoset =
      (fun δ ↦ linPerm (ZMod.unitOfCoprime 5 (by decide) : (ZMod 7)ˣ) * δ) ''
        (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) := by
  have hpsi : psiSeven = affPerm (ZMod.unitOfCoprime 5 (by decide) : (ZMod 7)ˣ) 3 := by
    ext i
    fin_cases i <;> decide
  rw [psiSevenCoset_def, hpsi]
  exact leftCoset_dihedral_affPerm (ZMod.unitOfCoprime 5 (by decide) : (ZMod 7)ˣ) 3

/-- In `S₇`, `psiSevenSqCoset` equals the linear coset `π_3 D_7`. -/
theorem psiSevenSqCoset_eq_leftCoset_linPerm_three :
    psiSevenSqCoset =
      (fun δ ↦ linPerm (ZMod.unitOfCoprime 3 (by decide) : (ZMod 7)ˣ) * δ) ''
        (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) := by
  let u₃ : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by decide)
  let u₄ : (ZMod 7)ˣ := ZMod.unitOfCoprime 4 (by decide)
  have hsq : psiSeven ^ 2 = affPerm u₄ 4 := by
    ext i
    fin_cases i <;> decide
  have hu : u₄ = u₃ * (-1 : (ZMod 7)ˣ) := by
    decide
  have hneg1 : linPerm (-1 : (ZMod 7)ˣ) ∈ dihedralPermSubgroup 7 := by
    rw [linPerm_def, affPerm_mem_dihedralPermSubgroup_iff]
    exact Or.inr rfl
  rw [psiSevenSqCoset_def, hsq, leftCoset_dihedral_affPerm u₄ 4, hu, ← linPerm_mul]
  exact leftCoset_mul_leftCoset_mem_dihedral_eq hneg1

/-- In `S₇`, every element of `psiSevenCoset` has its skew `σ ^ (-2 : ℤ)` in `psiSevenCoset`. -/
theorem skew_inv_sq_mem_psiSevenCoset {σ : Equiv.Perm (ZMod 7)} (hσ : σ ∈ psiSevenCoset) :
    σ ^ (-2 : ℤ) ∈ psiSevenCoset := by
  have hskew := (isNarySubgroup_iff_skew (by decide : 3 ≤ 4)).mp isNarySubgroup_psiSevenCoset |>.2
  simpa using hskew σ hσ

/-- In `S₇`, every element of `psiSevenCoset` has its inverse in `psiSevenSqCoset`. -/
theorem inv_mem_psiSevenSqCoset_of_mem_psiSevenCoset {σ : Equiv.Perm (ZMod 7)}
    (hσ : σ ∈ psiSevenCoset) : σ⁻¹ ∈ psiSevenSqCoset := by
  have hskew : σ ^ (-2 : ℤ) ∈ psiSevenCoset := skew_inv_sq_mem_psiSevenCoset hσ
  have heq : σ * σ ^ (-2 : ℤ) = σ⁻¹ := by
    calc σ * σ ^ (-2 : ℤ) = σ ^ (1 : ℤ) * σ ^ (-2 : ℤ) := by rw [zpow_one]
      _ = σ ^ (1 + (-2 : ℤ)) := (zpow_add σ 1 (-2)).symm
      _ = σ⁻¹ := by norm_num
  rw [← heq]
  exact psiSevenCoset_mul_psiSevenCoset_subset (Set.mul_mem_mul hσ hskew)

/-- In `S₇`, no element of `psiSevenCoset` has its inverse in `psiSevenCoset`. -/
theorem inv_notMem_psiSevenCoset_of_mem_psiSevenCoset {σ : Equiv.Perm (ZMod 7)}
    (hσ : σ ∈ psiSevenCoset) : σ⁻¹ ∉ psiSevenCoset :=
  Set.disjoint_right.mp disjoint_psiSevenCoset_psiSevenSqCoset
    (inv_mem_psiSevenSqCoset_of_mem_psiSevenCoset hσ)

/-- Counterexample: the panmagic coset `π_3 D_7` (`= psiSevenSqCoset`) is not closed under
`3`-ary multiplication. -/
theorem not_isClosedUnderNaryMul_three_linPerm_three_seven :
    ¬ ((fun δ ↦ linPerm (ZMod.unitOfCoprime 3 (by decide) : (ZMod 7)ˣ) * δ) ''
      (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7)))).IsClosedUnderNaryMul 3 := by
  rw [← psiSevenSqCoset_eq_leftCoset_linPerm_three]
  exact isStrictlyNary_psiSevenSqCoset.2.2 3 (by decide) (by decide)

/-- Counterexample: `π_3 D_7` is not a `3`-ary subgroup of `S₇`. -/
theorem not_isNarySubgroup_three_linPerm_three_seven :
    ¬ ((fun δ ↦ linPerm (ZMod.unitOfCoprime 3 (by decide) : (ZMod 7)ˣ) * δ) ''
      (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7)))).IsNarySubgroup 3 :=
  fun h ↦ not_isClosedUnderNaryMul_three_linPerm_three_seven h.1

/-- `π_3 D_7` is a `4`-ary subgroup of `S₇`. -/
theorem isNarySubgroup_four_linPerm_three_seven :
    ((fun δ ↦ linPerm (ZMod.unitOfCoprime 3 (by decide) : (ZMod 7)ˣ) * δ) ''
      (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7)))).IsNarySubgroup 4 := by
  rw [← psiSevenSqCoset_eq_leftCoset_linPerm_three]
  exact isNarySubgroup_psiSevenSqCoset

/-- `π_3 D_7` is strictly `4`-ary in `S₇` (refuting the remark calling `π_3 D_7` ternary). -/
theorem isStrictlyNary_four_linPerm_three_seven :
    ((fun δ ↦ linPerm (ZMod.unitOfCoprime 3 (by decide) : (ZMod 7)ˣ) * δ) ''
      (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7)))).IsStrictlyNary 4 := by
  rw [← psiSevenSqCoset_eq_leftCoset_linPerm_three]
  exact isStrictlyNary_psiSevenSqCoset

/-- No affine panmagic coset of `D_7` is a `3`-ary subgroup of `S₇`. -/
theorem not_exists_isAffinePanmagicCoset_isNarySubgroup_three_seven :
    ¬ ∃ C : Set (Equiv.Perm (ZMod 7)), IsAffinePanmagicCoset 7 C ∧ C.IsNarySubgroup 3 := by
  rintro ⟨C, hpan, h3⟩
  have hnot2 : ¬ C.IsClosedUnderNaryMul 2 := by
    intro h2
    obtain ⟨τ, _, heq, hpan_mem⟩ := hpan
    have hτ : τ ∈ C := by
      rw [heq]
      exact ⟨1, one_mem _, mul_one _⟩
    have hτinv : τ⁻¹ ∈ C := isNarySubgroup_three_inv_mem h3 hτ
    have h1 : (1 : Equiv.Perm (ZMod 7)) ∈ C := by
      simpa using (Set.isClosedUnderNaryMul_two_iff C).mp h2 τ hτ τ⁻¹ hτinv
    exact not_isPanmagicPerm_of_mem_dihedralPermSubgroup (by decide) (one_mem _) (hpan_mem 1 h1)
  have hstrict : C.IsStrictlyNary 3 := by
    refine ⟨by omega, h3.1, fun N' hN' hlt ↦ ?_⟩
    have hN2 : N' = 2 := by omega
    rwa [hN2]
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨k, hk0, hk⟩ :=
    (exists_isAffinePanmagicCoset_isStrictlyNary_three_iff_nat (p := 7) (by decide)).mp
      ⟨C, hpan, hstrict⟩
  omega

/-- No affine panmagic coset of `D_7` is closed under `3`-ary multiplication. -/
theorem not_exists_isAffinePanmagicCoset_isClosedUnderNaryMul_three_seven :
    ¬ ∃ C : Set (Equiv.Perm (ZMod 7)),
      IsAffinePanmagicCoset 7 C ∧ C.IsClosedUnderNaryMul 3 := by
  rintro ⟨C, hpan, h3⟩
  exact not_exists_isAffinePanmagicCoset_isNarySubgroup_three_seven
    ⟨C, hpan, Set.IsNarySubgroup.of_finite (by decide) (Set.toFinite C) h3⟩

end DimFiveAndSeven

/-! ### 4. Finite N-ary Subgroup Theorem, Post Coset Theorem, and Quotient Order Strict Arity -/

section FiniteAndPost

variable {G : Type*} [Group G]

/-- **Finite $N$-ary subgroup theorem**: every finite subset `C ⊆ G` closed under `N`-ary
multiplication (`2 ≤ N`) is automatically an `N`-ary subgroup of `G`. -/
theorem finite_isClosedUnderNaryMul_isNarySubgroup {C : Set G} {N : ℕ} (hN : 2 ≤ N)
    (hfin : C.Finite) (hC : C.IsClosedUnderNaryMul N) : C.IsNarySubgroup N :=
  Set.IsNarySubgroup.of_finite hN hfin hC

/-- For any nonempty finite subset `C ⊆ G` closed under `N`-ary multiplication (`2 ≤ N`), its
Post associate `C.postAssociate N` is the carrier of a binary subgroup of `G`. -/
theorem finite_postAssociate_exists_subgroup {C : Set G} {N : ℕ} (hN : 2 ≤ N)
    (hne : C.Nonempty) (hfin : C.Finite) (hC : C.IsClosedUnderNaryMul N) :
    ∃ H : Subgroup G, (H : Set G) = C.postAssociate N :=
  Set.exists_subgroup_postAssociate_of_finite hN hne hfin hC

/-- When `H` is normal in `Htilde` and `b ∈ Htilde`, the left coset `b * H` equals the right
coset `H * b`. -/
theorem leftCoset_eq_rightCoset_of_normal {H Htilde : Subgroup G} (hle : H ≤ Htilde)
    [hnorm : (H.subgroupOf Htilde).Normal] {b : G} (hb : b ∈ Htilde) :
    (fun h : G ↦ b * h) '' (H : Set G) = (fun h : G ↦ h * b) '' (H : Set G) := by
  ext x
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hconj : (⟨b, hb⟩ : Htilde) * ⟨h, hle hh⟩ * (⟨b, hb⟩ : Htilde)⁻¹ ∈
        H.subgroupOf Htilde :=
      hnorm.conj_mem _ hh ⟨b, hb⟩
    refine ⟨b * h * b⁻¹, Subgroup.mem_subgroupOf.mp hconj, ?_⟩
    simp [mul_assoc]
  · rintro ⟨h, hh, rfl⟩
    have hconj : (⟨b, hb⟩ : Htilde)⁻¹ * ⟨h, hle hh⟩ * ((⟨b, hb⟩ : Htilde)⁻¹)⁻¹ ∈
        H.subgroupOf Htilde :=
      hnorm.conj_mem _ hh (⟨b, hb⟩ : Htilde)⁻¹
    refine ⟨b⁻¹ * h * b, ?_, ?_⟩
    · simpa [inv_inv] using Subgroup.mem_subgroupOf.mp hconj
    · simp [mul_assoc]

/-- **Post coset theorem**: if `H ≤ Htilde` is a normal subgroup of `Htilde` with quotient
isomorphic to `Multiplicative (ZMod (N - 1))` (`2 ≤ N`), then for every `b ∈ Htilde`, the left
coset `b * H` and right coset `H * b` coincide and are `N`-ary subgroups of `G`. -/
theorem postCoset_isNarySubgroup {H Htilde : Subgroup G} {N : ℕ} (hle : H ≤ Htilde)
    [hnorm : (H.subgroupOf Htilde).Normal] (hN : 2 ≤ N)
    (e : (Htilde ⧸ H.subgroupOf Htilde) ≃* Multiplicative (ZMod (N - 1)))
    {b : G} (hb : b ∈ Htilde) :
    (fun h : G ↦ b * h) '' (H : Set G) = (fun h : G ↦ h * b) '' (H : Set G) ∧
      ((fun h : G ↦ b * h) '' (H : Set G)).IsNarySubgroup N ∧
      ((fun h : G ↦ h * b) '' (H : Set G)).IsNarySubgroup N := by
  have hpow : ∀ x ∈ Htilde, x ^ (N - 1) ∈ H := by
    intro x hx
    have heq : (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨x, hx⟩) ^ (N - 1) = 1 := by
      apply e.injective
      rw [map_pow, map_one]
      have hz :
          ((N - 1 : ℕ) • (e (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨x, hx⟩)).toAdd) = 0 := by
        simp [nsmul_eq_mul]
      exact congrArg Multiplicative.ofAdd hz
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at heq
    exact heq
  have hcos : (fun h : G ↦ b * h) '' (H : Set G) = (fun h : G ↦ h * b) '' (H : Set G) :=
    leftCoset_eq_rightCoset_of_normal hle hb
  have hleft : ((fun h : G ↦ b * h) '' (H : Set G)).IsNarySubgroup N :=
    Subgroup.isNarySubgroup_leftCoset hle hN hpow hb
  refine ⟨hcos, hleft, ?_⟩
  rwa [← hcos]

private lemma mem_leftCoset_iff_quotient_mk {H Htilde : Subgroup G} (hle : H ≤ Htilde)
    [hnorm : (H.subgroupOf Htilde).Normal] {b : G} (hb : b ∈ Htilde) {x : G} :
    x ∈ (fun h : G ↦ b * h) '' (H : Set G) ↔
      ∃ hx : x ∈ Htilde,
        QuotientGroup.mk' (H.subgroupOf Htilde) ⟨x, hx⟩ =
          QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩ := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨Htilde.mul_mem hb (hle hh), ?_⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    change (b * h)⁻¹ * b ∈ H
    simpa [mul_inv_rev, mul_assoc] using H.inv_mem hh
  · rintro ⟨hx, hmk⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hmk
    have hxb : x⁻¹ * b ∈ H := hmk
    have hbx : b⁻¹ * x ∈ H := by
      simpa [mul_inv_rev] using H.inv_mem hxb
    exact ⟨b⁻¹ * x, hbx, mul_inv_cancel_left b x⟩

private lemma list_prod_mem_leftCoset_quotient_mk {H Htilde : Subgroup G} (hle : H ≤ Htilde)
    [hnorm : (H.subgroupOf Htilde).Normal] {b : G} (hb : b ∈ Htilde) (l : List G)
    (hm : ∀ a ∈ l, a ∈ (fun h : G ↦ b * h) '' (H : Set G)) :
    ∃ hp : l.prod ∈ Htilde,
      QuotientGroup.mk' (H.subgroupOf Htilde) ⟨l.prod, hp⟩ =
        (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩) ^ l.length := by
  induction l with
  | nil =>
    refine ⟨Htilde.one_mem, ?_⟩
    simp only [List.length_nil, pow_zero]
    exact map_one _
  | cons a as ih =>
    have ha_coset : a ∈ (fun h : G ↦ b * h) '' (H : Set G) := hm a List.mem_cons_self
    obtain ⟨ha_Htilde, ha_mk⟩ := (mem_leftCoset_iff_quotient_mk hle hb).mp ha_coset
    obtain ⟨has_Htilde, has_mk⟩ :=
      ih (fun u hu ↦ hm u (List.mem_cons_of_mem a hu))
    have hp : (a :: as).prod ∈ Htilde := by
      rw [List.prod_cons]
      exact Htilde.mul_mem ha_Htilde has_Htilde
    refine ⟨hp, ?_⟩
    have hsplit : (⟨(a :: as).prod, hp⟩ : Htilde) = ⟨a, ha_Htilde⟩ * ⟨as.prod, has_Htilde⟩ :=
      Subtype.ext List.prod_cons
    rw [hsplit, map_mul, ha_mk, has_mk, List.length_cons, pow_succ']

/-- Under the hypotheses of the Post coset theorem, the strict arity of the coset `b * H` is
`orderOf q + 1`, where `q` is the image of `b` in the quotient group `Htilde ⧸ H`. -/
theorem isStrictlyNary_eq_orderOf_quotient_add_one {H Htilde : Subgroup G} {N : ℕ}
    (hle : H ≤ Htilde) [hnorm : (H.subgroupOf Htilde).Normal] (hN : 2 ≤ N)
    (hpow : ∀ x ∈ Htilde, x ^ (N - 1) ∈ H) {b : G} (hb : b ∈ Htilde) :
    ((fun h : G ↦ b * h) '' (H : Set G)).IsStrictlyNary
      (orderOf (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩) + 1) := by
  let q := QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩
  have hqpow : q ^ (N - 1) = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hpow b hb
  have hfin : IsOfFinOrder q := isOfFinOrder_iff_pow_eq_one.mpr ⟨N - 1, by omega, hqpow⟩
  have hord_pos : 0 < orderOf q := hfin.orderOf_pos
  have hclosed : ((fun h : G ↦ b * h) '' (H : Set G)).IsClosedUnderNaryMul (orderOf q + 1) := by
    intro l hl hmem
    obtain ⟨hp, hmk⟩ := list_prod_mem_leftCoset_quotient_mk hle hb l hmem
    rw [hl, pow_succ, pow_orderOf_eq_one, one_mul] at hmk
    exact (mem_leftCoset_iff_quotient_mk hle hb).mpr ⟨hp, hmk⟩
  change 2 ≤ orderOf q + 1 ∧ _
  refine ⟨by omega, hclosed, fun N' hN' hlt hmul' ↦ ?_⟩
  have hlt_q : N' < orderOf q + 1 := hlt
  have hb_coset : b ∈ (fun h : G ↦ b * h) '' (H : Set G) := ⟨1, H.one_mem, mul_one b⟩
  have hpow' : b ^ N' ∈ (fun h : G ↦ b * h) '' (H : Set G) := by
    simpa using hmul' (List.replicate N' b) List.length_replicate
      (fun x hx ↦ (List.eq_of_mem_replicate hx) ▸ hb_coset)
  obtain ⟨_, hmk⟩ := (mem_leftCoset_iff_quotient_mk hle hb).mp hpow'
  have hq : q ^ (N' - 1) = 1 := by
    have hsub : (⟨b ^ N', Htilde.pow_mem hb N'⟩ : Htilde) = ⟨b, hb⟩ ^ N' := Subtype.ext rfl
    change QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b ^ N', Htilde.pow_mem hb N'⟩ = q at hmk
    rw [hsub, map_pow] at hmk
    have hN'1 : N' = (N' - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs at hmk => rw [hN'1, pow_add, pow_one]
    exact mul_right_cancel (hmk.trans (one_mul q).symm)
  exact pow_ne_one_of_lt_orderOf (by omega) (by omega) hq

/-- Under the hypotheses of the Post coset theorem, every coset `b * H` is also an
`(orderOf q + 1)`-ary subgroup of `G`, where `q` is the image of `b` in `Htilde ⧸ H`. -/
theorem isNarySubgroup_eq_orderOf_quotient_add_one {H Htilde : Subgroup G} {N : ℕ}
    (hle : H ≤ Htilde) [hnorm : (H.subgroupOf Htilde).Normal] (hN : 2 ≤ N)
    (hpow : ∀ x ∈ Htilde, x ^ (N - 1) ∈ H) {b : G} (hb : b ∈ Htilde) :
    ((fun h : G ↦ b * h) '' (H : Set G)).IsNarySubgroup
      (orderOf (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩) + 1) := by
  let q := QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩
  have hstrict := isStrictlyNary_eq_orderOf_quotient_add_one hle hN hpow hb
  refine ⟨hstrict.2.1, fun a ha ↦ ?_⟩
  obtain ⟨ha_Htilde, ha_mk⟩ := (mem_leftCoset_iff_quotient_mk hle hb).mp ha
  have ha_pow_Htilde : a ^ (3 - 2 * ((orderOf q + 1 : ℕ) : ℤ)) ∈ Htilde :=
    Htilde.zpow_mem ha_Htilde _
  rw [mem_leftCoset_iff_quotient_mk hle hb]
  refine ⟨ha_pow_Htilde, ?_⟩
  have hsub : (⟨a ^ (3 - 2 * ((orderOf q + 1 : ℕ) : ℤ)), ha_pow_Htilde⟩ : Htilde) =
      ⟨a, ha_Htilde⟩ ^ (3 - 2 * ((orderOf q + 1 : ℕ) : ℤ)) := Subtype.ext rfl
  rw [hsub, map_zpow, ha_mk]
  change q ^ (3 - 2 * ((orderOf q + 1 : ℕ) : ℤ)) = q
  have hexp : 3 - 2 * ((orderOf q + 1 : ℕ) : ℤ) = 1 + (orderOf q : ℤ) * (-2 : ℤ) := by
    push_cast
    ring
  rw [hexp, zpow_add, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]

/-- Quotient-order strict arity formula specialized to a cyclic quotient isomorphism
`e : (Htilde ⧸ H.subgroupOf Htilde) ≃* Multiplicative (ZMod (N - 1))`. -/
theorem isStrictlyNary_eq_orderOf_quotient_add_one_of_mulEquiv_zmod {H Htilde : Subgroup G}
    {N : ℕ} (hle : H ≤ Htilde) [hnorm : (H.subgroupOf Htilde).Normal] (hN : 2 ≤ N)
    (e : (Htilde ⧸ H.subgroupOf Htilde) ≃* Multiplicative (ZMod (N - 1)))
    {b : G} (hb : b ∈ Htilde) :
    ((fun h : G ↦ b * h) '' (H : Set G)).IsStrictlyNary
      (orderOf (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩) + 1) := by
  have hpow : ∀ x ∈ Htilde, x ^ (N - 1) ∈ H := by
    intro x hx
    have heq : (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨x, hx⟩) ^ (N - 1) = 1 := by
      apply e.injective
      rw [map_pow, map_one]
      have hz :
          ((N - 1 : ℕ) • (e (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨x, hx⟩)).toAdd) = 0 := by
        simp [nsmul_eq_mul]
      exact congrArg Multiplicative.ofAdd hz
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at heq
    exact heq
  exact isStrictlyNary_eq_orderOf_quotient_add_one hle hN hpow hb

end FiniteAndPost

/-! ### 5. N-ary Group Packaging of Panmagic Permutations in Prime Dimensions -/

section NaryPanmagic

/-- Over a prime `p`, a unit `a : (ZMod p)ˣ` is panmagic if and only if
`(a : ZMod p) ≠ 0 ∧ (a : ZMod p) ≠ 1 ∧ (a : ZMod p) ≠ -1`. -/
theorem isPanmagicUnit_iff_ne_zero_one_neg_one {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) :
    IsPanmagicUnit a ↔ (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ≠ 1 ∧ (a : ZMod p) ≠ -1 := by
  rw [isPanmagicUnit_iff_ne_one_and_ne_neg_one]
  simp only [ne_eq, Units.ext_iff, Units.val_one, Units.val_neg]
  exact ⟨fun ⟨h1, hm1⟩ ↦ ⟨a.ne_zero, h1, hm1⟩, fun ⟨_, h1, hm1⟩ ↦ ⟨h1, hm1⟩⟩

/-- Local N-ary panmagic packaging: for prime `5 ≤ p` and panmagic unit `a : (ZMod p)ˣ`,
`linPerm a * D_p` consists of panmagic permutations and is a strictly `N`-ary subgroup of `S_p`
with `N = orderOf (a ^ 2) + 1`, Post associate `D_p`, and Post cover `⟨linPerm a, D_p⟩`. -/
theorem naryPanmagic_local {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {a : (ZMod p)ˣ}
    (ha : IsPanmagicUnit a) :
    let N := orderOf (a ^ 2) + 1
    let C : Set (Equiv.Perm (ZMod p)) :=
      (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))
    3 ≤ N ∧
      (∀ σ ∈ C, IsPanmagicPerm σ) ∧
      C.IsNarySubgroup N ∧
      C.IsStrictlyNary N ∧
      C.postAssociate N = (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))) ∧
      Set.postCover C =
        Subgroup.closure
          (insert (linPerm a) (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))) := by
  have h := primeStrictArity hp5 ha
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Global N-ary panmagic packaging: for prime `5 ≤ p` and any panmagic unit `a : (ZMod p)ˣ`,
let `N' = (p + 1) / 2` and `C = linPerm a * D_p`. Then `C` consists of panmagic permutations, `C`
is an `N'`-ary subgroup of `S_p` with Post associate `C.postAssociate N' = D_p`, and `C` is a
left-and-right coset of the normal subgroup `D_p` inside the common covering group
`affinePermSubgroup p`, with cyclic quotient `affinePermSubgroup p ⧸ D_p ≃* ZMod (N' - 1)`. -/
theorem naryPanmagic_global {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {a : (ZMod p)ˣ}
    (ha : IsPanmagicUnit a) :
    let N' := (p + 1) / 2
    let C : Set (Equiv.Perm (ZMod p)) :=
      (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))
    3 ≤ N' ∧
      (∀ σ ∈ C, IsPanmagicPerm σ) ∧
      C.IsNarySubgroup N' ∧
      C.postAssociate N' = (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))) ∧
      linPerm a ∈ affinePermSubgroup p ∧
      Set.postCover C ≤ affinePermSubgroup p ∧
      C = (fun δ ↦ δ * linPerm a) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))) ∧
      ((dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p)).Normal ∧
      Nonempty ((affinePermSubgroup p ⧸
        (dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p)) ≃*
          Multiplicative (ZMod (N' - 1))) := by
  intro N' C
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hN1 : N' - 1 = (p - 1) / 2 := by
    obtain ⟨k, rfl⟩ := hodd
    dsimp only [N']
    omega
  obtain ⟨r, hr⟩ := exists_primitiveRoot_units_zmod p
  let e_raw := affinePermQuotientMulEquiv hp5 hr
  let e : (affinePermSubgroup p ⧸
      (dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p)) ≃*
        Multiplicative (ZMod (N' - 1)) :=
    hN1.symm ▸ e_raw
  have hpost := postCoset_isNarySubgroup (dihedralPermSubgroup_le_affinePermSubgroup p)
    (by omega : 2 ≤ N') e (linPerm_mem_affinePermSubgroup a)
  have hpan : ∀ σ ∈ C, IsPanmagicPerm σ := by
    rintro σ ⟨δ, hδ, rfl⟩
    exact (isPanmagicPerm_linPerm_mul_of_mem_dihedral a hδ).mpr ha
  have hpa : C.postAssociate N' = (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))) := by
    rw [Set.postAssociate_def,
      naryPow_leftCoset_dihedral (linPerm_mem_affinePermSubgroup a) (by omega : 1 ≤ N' - 1),
      linPerm_pow]
    have hsq : (a ^ (N' - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm (N' - 1) 2, pow_mul, hN1]
      exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_sq_dvd_sub_one_div_two (by omega) a)
    have hdihed : a ^ (N' - 1) = 1 ∨ a ^ (N' - 1) = -1 := by
      simp only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg] at hsq ⊢
      exact sq_eq_one_iff.mp hsq
    have hmemD : linPerm (a ^ (N' - 1)) ∈ dihedralPermSubgroup p := by
      rw [linPerm_def, affPerm_mem_dihedralPermSubgroup_iff]
      exact hdihed
    ext σ
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      exact mul_mem hmemD hδ
    · intro hσ
      exact ⟨(linPerm (a ^ (N' - 1)))⁻¹ * σ, mul_mem (inv_mem hmemD) hσ,
        mul_inv_cancel_left _ _⟩
  have hcov_le : Set.postCover C ≤ affinePermSubgroup p := by
    rw [Set.postCover_le_iff]
    rintro σ ⟨δ, hδ, rfl⟩
    exact (affinePermSubgroup p).mul_mem (linPerm_mem_affinePermSubgroup a)
      (dihedralPermSubgroup_le_affinePermSubgroup p hδ)
  exact ⟨by omega, hpan, hpost.2.1, hpa, linPerm_mem_affinePermSubgroup a, hcov_le, hpost.1,
    dihedralPermSubgroup_normal_affinePermSubgroup p, ⟨e⟩⟩

/-- Global N-ary panmagic packaging formulated directly from `a : ZMod p` with
`a ≠ 0`, `a ≠ 1`, `a ≠ -1`. -/
theorem naryPanmagic_global_of_ne {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {a : ZMod p}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (haneg : a ≠ -1) :
    let u : (ZMod p)ˣ := (isUnit_iff_ne_zero.mpr ha0).unit
    let N' := (p + 1) / 2
    let C : Set (Equiv.Perm (ZMod p)) :=
      (fun δ ↦ linPerm u * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))
    IsPanmagicUnit u ∧
      3 ≤ N' ∧
      (∀ σ ∈ C, IsPanmagicPerm σ) ∧
      C.IsNarySubgroup N' ∧
      C.postAssociate N' = (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))) ∧
      Set.postCover C ≤ affinePermSubgroup p ∧
      ((dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p)).Normal := by
  let u : (ZMod p)ˣ := (isUnit_iff_ne_zero.mpr ha0).unit
  have hu : IsPanmagicUnit u := by
    rw [isPanmagicUnit_iff_ne_zero_one_neg_one]
    exact ⟨ha0, ha1, haneg⟩
  have hglob := naryPanmagic_global hp5 hu
  exact ⟨hu, hglob.1, hglob.2.1, hglob.2.2.1, hglob.2.2.2.1, hglob.2.2.2.2.2.1,
    hglob.2.2.2.2.2.2.2.1⟩

private lemma isPanmagicUnit_three_zmod_five :
    IsPanmagicUnit (ZMod.unitOfCoprime 3 (by decide) : (ZMod 5)ˣ) :=
  (@isPanmagicUnit_iff_ne_zero_one_neg_one 5 ⟨by decide⟩ _).mpr
    (by simp only [ZMod.coe_unitOfCoprime]; decide)

private lemma orderOf_three_zmod_five :
    orderOf (ZMod.unitOfCoprime 3 (by decide) : (ZMod 5)ˣ) = 4 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
  interval_cases m <;> exact absurd hpow (by decide)

private lemma orderOf_sq_three_zmod_five :
    orderOf ((ZMod.unitOfCoprime 3 (by decide) : (ZMod 5)ˣ) ^ 2) = 2 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
  interval_cases m
  exact absurd hpow (by decide)

private lemma orderOf_two_zmod_thirteen :
    orderOf (ZMod.unitOfCoprime 2 (by decide) : (ZMod 13)ˣ) = 12 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
  interval_cases m <;> exact absurd hpow (by decide)

private lemma isPanmagicUnit_four_zmod_thirteen :
    IsPanmagicUnit ((ZMod.unitOfCoprime 2 (by decide) : (ZMod 13)ˣ) ^ 2) :=
  (@isPanmagicUnit_iff_ne_zero_one_neg_one 13 ⟨by decide⟩ _).mpr
    (by simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]; decide)

private lemma orderOf_sq_four_zmod_thirteen :
    orderOf (((ZMod.unitOfCoprime 2 (by decide) : (ZMod 13)ˣ) ^ 2) ^ 2) = 3 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
  interval_cases m <;> exact absurd hpow (by decide)

private lemma isPanmagicUnit_five_zmod_thirteen :
    IsPanmagicUnit (ZMod.unitOfCoprime 5 (by decide) : (ZMod 13)ˣ) :=
  (@isPanmagicUnit_iff_ne_zero_one_neg_one 13 ⟨by decide⟩ _).mpr
    (by simp only [ZMod.coe_unitOfCoprime]; decide)

private lemma orderOf_sq_five_zmod_thirteen :
    orderOf ((ZMod.unitOfCoprime 5 (by decide) : (ZMod 13)ˣ) ^ 2) = 2 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
  interval_cases m
  exact absurd hpow (by decide)

/-- Concrete witness at `p = 5`: `psiFiveCoset = π_3 D_5` is strictly `3`-ary
(matching `(5 + 1) / 2 = 3`), closed under inversion, has Post associate `D_5`, has Post cover
`Aff(ZMod 5)`, and consists precisely of all panmagic permutations in `S₅`. -/
theorem naryPanmagic_five :
    let a : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by decide)
    IsPanmagicUnit a ∧
      psiFiveCoset =
        (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) ∧
      orderOf (a ^ 2) + 1 = 3 ∧
      psiFiveCoset.IsNarySubgroup 3 ∧
      psiFiveCoset.IsStrictlyNary 3 ∧
      psiFiveCoset.postAssociate 3 = (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) ∧
      Set.postCover psiFiveCoset = affinePermSubgroup 5 ∧
      (∀ σ ∈ psiFiveCoset, IsPanmagicPerm σ ∧ σ⁻¹ ∈ psiFiveCoset) := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  let a : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by decide)
  have ha : IsPanmagicUnit a := isPanmagicUnit_three_zmod_five
  have hord : orderOf (a ^ 2) + 1 = 3 := by
    dsimp only [a]
    rw [orderOf_sq_three_zmod_five]
  have hloc := naryPanmagic_local (p := 5) (by decide) ha
  rw [hord, ← psiFiveCoset_eq_leftCoset_linPerm_three] at hloc
  have hcov : Set.postCover psiFiveCoset = affinePermSubgroup 5 := by
    have hz : Subgroup.zpowers a = ⊤ :=
      (zpowers_eq_top_iff_orderOf_eq a).mpr orderOf_three_zmod_five
    rw [psiFiveCoset_eq_leftCoset_linPerm_three]
    exact (isStrictlyNary_leftCoset_primitiveRoot (p := 5) (by decide) hz).2.2.2
  refine ⟨ha, psiFiveCoset_eq_leftCoset_linPerm_three, hord, hloc.2.2.1,
    hloc.2.2.2.1, hloc.2.2.2.2.1, hcov, fun σ hσ ↦ ?_⟩
  exact ⟨hloc.2.1 σ hσ, isNarySubgroup_three_inv_mem hloc.2.2.1 hσ⟩

/-- Non-trivial witness at `p = 13` connecting the local and global `N`-ary theorems:
for primitive root `r = 2` (`7`-ary with Post cover `Aff(ZMod 13)`), `a = r ^ 2 = 4` is strictly
`4`-ary with proper Post cover `< Aff(ZMod 13)`, yet is also `7`-ary (`(13 + 1) / 2 = 7`) with
Post associate `D_13` at both arities `4` and `7`, and `b = 5` is strictly `3`-ary (ternary,
closed under inversion) while also `7`-ary inside `Aff(ZMod 13)`. -/
theorem naryPanmagic_thirteen_witness :
    let r : (ZMod 13)ˣ := ZMod.unitOfCoprime 2 (by decide)
    let a : (ZMod 13)ˣ := r ^ 2
    let b : (ZMod 13)ˣ := ZMod.unitOfCoprime 5 (by decide)
    let C_r : Set (Equiv.Perm (ZMod 13)) :=
      (fun δ ↦ linPerm r * δ) '' (dihedralPermSubgroup 13 : Set (Equiv.Perm (ZMod 13)))
    let C_a : Set (Equiv.Perm (ZMod 13)) :=
      (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup 13 : Set (Equiv.Perm (ZMod 13)))
    let C_b : Set (Equiv.Perm (ZMod 13)) :=
      (fun δ ↦ linPerm b * δ) '' (dihedralPermSubgroup 13 : Set (Equiv.Perm (ZMod 13)))
    (C_r.IsNarySubgroup 7 ∧ C_r.IsStrictlyNary 7 ∧ Set.postCover C_r = affinePermSubgroup 13) ∧
      (C_a.IsNarySubgroup 4 ∧ C_a.IsStrictlyNary 4 ∧ C_a.IsNarySubgroup 7 ∧
        C_a.postAssociate 4 = (dihedralPermSubgroup 13 : Set (Equiv.Perm (ZMod 13))) ∧
        C_a.postAssociate 7 = (dihedralPermSubgroup 13 : Set (Equiv.Perm (ZMod 13))) ∧
        Set.postCover C_a ≠ affinePermSubgroup 13) ∧
      (C_b.IsNarySubgroup 3 ∧ C_b.IsStrictlyNary 3 ∧ C_b.IsNarySubgroup 7 ∧
        (∀ σ ∈ C_b, σ⁻¹ ∈ C_b)) := by
  intro r a b C_r C_a C_b
  have hp13 : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hr : Subgroup.zpowers r = ⊤ :=
    (zpowers_eq_top_iff_orderOf_eq r).mpr orderOf_two_zmod_thirteen
  have hglob_r := isStrictlyNary_leftCoset_primitiveRoot (p := 13) (by decide) hr
  have ha : IsPanmagicUnit a := isPanmagicUnit_four_zmod_thirteen
  have ha_ord : orderOf (a ^ 2) + 1 = 4 := by
    dsimp only [a, r]
    rw [orderOf_sq_four_zmod_thirteen]
  have hloc_a := naryPanmagic_local (p := 13) (by decide) ha
  have hglob_a := naryPanmagic_global (p := 13) (by decide) ha
  rw [ha_ord] at hloc_a
  have hcov_ne : Set.postCover C_a ≠ affinePermSubgroup 13 :=
    witness_primeStrictArity_thirteen.2.2.2.2
  have hb : IsPanmagicUnit b := isPanmagicUnit_five_zmod_thirteen
  have hb_ord : orderOf (b ^ 2) + 1 = 3 := by
    dsimp only [b]
    rw [orderOf_sq_five_zmod_thirteen]
  have hloc_b := naryPanmagic_local (p := 13) (by decide) hb
  have hglob_b := naryPanmagic_global (p := 13) (by decide) hb
  rw [hb_ord] at hloc_b
  refine ⟨⟨hglob_r.1, hglob_r.2.2.1, hglob_r.2.2.2⟩,
    ⟨hloc_a.2.2.1, hloc_a.2.2.2.1, hglob_a.2.2.1, hloc_a.2.2.2.2.1, hglob_a.2.2.2.1, hcov_ne⟩,
    ⟨hloc_b.2.2.1, hloc_b.2.2.2.1, hglob_b.2.2.1, fun σ hσ ↦
      isNarySubgroup_three_inv_mem hloc_b.2.2.1 hσ⟩⟩

end NaryPanmagic

end Papers.arxiv_2606_22221
