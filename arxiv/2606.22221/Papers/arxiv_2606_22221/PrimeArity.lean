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
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2606_22221.Affine
public import Papers.arxiv_2606_22221.Permutations

import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closure Under $N$-ary Multiplication in Prime Dimensions

Formalization of the primitive-root preliminaries of Section 6 and Section 6.1 ("Closure under
$N$-ary multiplication") of Sergiy Koshkin and Jaeho Lee, "Panmagic permutations and N-ary
groups", arXiv:2606.22221, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22221.exists_primitiveRoot_units_zmod`,
  `Papers.arxiv_2606_22221.zpowers_eq_top_iff_orderOf_eq`,
  `Papers.arxiv_2606_22221.zpowers_eq_top_iff_isPrimitiveRoot`,
  `Papers.arxiv_2606_22221.orderOf_sq_of_zpowers_eq_top`,
  `Papers.arxiv_2606_22221.pow_sub_one_div_two_of_zpowers_eq_top`:
  existence and order/sign identities for primitive roots in `(ZMod p)ˣ`.
* `Papers.arxiv_2606_22221.affinePermSubgroup_eq_closure_linPerm_shiftPerm`,
  `Papers.arxiv_2606_22221.naryPow_leftCoset_dihedral`,
  `Papers.arxiv_2606_22221.leftCoset_dihedral_affPerm`,
  `Papers.arxiv_2606_22221.slopeHom`, `Papers.arxiv_2606_22221.sqSlopeHom`,
  `Papers.arxiv_2606_22221.sqSlopeHom_ker`:
  coset multiplication, power reduction, and squared-slope quotient homomorphisms.
* `Papers.arxiv_2606_22221.isPanmagicUnit_iff_ne_one_and_ne_neg_one`,
  `Papers.arxiv_2606_22221.not_isPanmagicPerm_of_mem_dihedralPermSubgroup`,
  `Papers.arxiv_2606_22221.five_le_of_isPanmagicUnit`,
  `Papers.arxiv_2606_22221.isPanmagicPerm_or_mem_dihedral_and_eq_linPerm_pow_mul_shiftPerm_pow`:
  panmagic/dihedral dichotomy and primitive-root normal form in `affinePermSubgroup p`.
* `Papers.arxiv_2606_22221.affinePermQuotientMulEquiv`,
  `Papers.arxiv_2606_22221.primeTheory`:
  global $(p+1)/2$-ary closure of primitive-root cosets, Post cover `affinePermSubgroup p`, and
  quotient isomorphism with `Multiplicative (ZMod ((p - 1) / 2))`.
* `Papers.arxiv_2606_22221.isStrictlyNary_unique`,
  `Papers.arxiv_2606_22221.isClosedUnderNaryMul_naryPow_of_primeTheory`,
  `Papers.arxiv_2606_22221.generatedAffineCosetQuotientMulEquiv`,
  `Papers.arxiv_2606_22221.primeStrictArity`:
  arity step closure, uniqueness of strict arity, and local strict `orderOf (a ^ 2) + 1`-ary
  classification of every panmagic coset via the Post coset theorem.
* `Papers.arxiv_2606_22221.IsAffinePanmagicCoset`,
  `Papers.arxiv_2606_22221.exists_isAffinePanmagicCoset_isStrictlyNary_iff`,
  `Papers.arxiv_2606_22221.exists_isAffinePanmagicCoset_isStrictlyNary_three_iff`,
  `Papers.arxiv_2606_22221.witness_primeStrictArity_thirteen`:
  existence criterion `p = 2 * (N - 1) * k + 1` for strictly `N`-ary affine panmagic cosets,
  the `4 * k + 1` ternary specialization, and concrete witnesses at `p = 5` and `p = 13`.

## Source correspondence

* Section 6 preliminaries: `exists_primitiveRoot_units_zmod`, `zpowers_eq_top_iff_orderOf_eq`,
  `zpowers_eq_top_iff_isPrimitiveRoot`, `orderOf_sq_of_zpowers_eq_top`,
  `pow_sub_one_div_two_of_zpowers_eq_top`, `affinePermSubgroup_eq_closure_linPerm_shiftPerm`.
* Section 6.1, Corollary 2:
  `isPanmagicUnit_iff_ne_one_and_ne_neg_one`, `not_isPanmagicPerm_of_mem_dihedralPermSubgroup`,
  `five_le_of_isPanmagicUnit`,
  `isPanmagicPerm_or_mem_dihedral_and_eq_linPerm_pow_mul_shiftPerm_pow`.
* Section 6.1, Theorem 4: `affinePermQuotientMulEquiv`, `primeTheory`.
* Section 6.1, Definition 5 and arity step: `isStrictlyNary_unique`,
  `isClosedUnderNaryMul_add_mul_sub_one_perm`, `isClosedUnderNaryMul_naryPow_of_primeTheory`.
* Section 6.1, Theorem 5: `generatedAffineCosetQuotientMulEquiv`,
  `primeStrictArity`.
* Section 6.1, Corollary 3: `IsAffinePanmagicCoset`,
  `isAffinePanmagicCoset_linPerm_pow_primitiveRoot`,
  `isStrictlyNary_linPerm_pow_primitiveRoot`,
  `exists_isAffinePanmagicCoset_isStrictlyNary_iff`,
  `exists_isAffinePanmagicCoset_isStrictlyNary_iff_nat`,
  `exists_isAffinePanmagicCoset_isStrictlyNary_three_iff`,
  `exists_isAffinePanmagicCoset_isStrictlyNary_three_iff_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22221

open scoped Pointwise

/-! ### 1. Primitive roots over `ZMod p` -/

private lemma natCard_units_zmod (p : ℕ) [Fact p.Prime] : Nat.card (ZMod p)ˣ = p - 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

/-- Existence of a primitive root modulo a prime `p`, as a generator of `(ZMod p)ˣ`. -/
theorem exists_primitiveRoot_units_zmod (p : ℕ) [Fact p.Prime] :
    ∃ r : (ZMod p)ˣ, Subgroup.zpowers r = ⊤ :=
  isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (ZMod p)ˣ)

/-- A unit `r : (ZMod p)ˣ` (`p` prime) generates `(ZMod p)ˣ` if and only if `orderOf r = p - 1`. -/
theorem zpowers_eq_top_iff_orderOf_eq {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ) :
    Subgroup.zpowers r = ⊤ ↔ orderOf r = p - 1 := by
  constructor
  · intro hr
    rw [orderOf_eq_card_of_zpowers_eq_top hr, natCard_units_zmod]
  · intro hord
    rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, hord, natCard_units_zmod]

/-- A unit `r : (ZMod p)ˣ` (`p` prime) generates `(ZMod p)ˣ` if and only if `(r : ZMod p)` is a
primitive `(p - 1)`-th root of unity. -/
theorem zpowers_eq_top_iff_isPrimitiveRoot {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ) :
    Subgroup.zpowers r = ⊤ ↔ IsPrimitiveRoot (r : ZMod p) (p - 1) := by
  rw [zpowers_eq_top_iff_orderOf_eq, IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]

/-- Existence of a primitive `(p - 1)`-th root of unity in `(ZMod p)ˣ` for any prime `p`. -/
theorem exists_isPrimitiveRoot_zmod (p : ℕ) [Fact p.Prime] :
    ∃ r : (ZMod p)ˣ, IsPrimitiveRoot (r : ZMod p) (p - 1) := by
  obtain ⟨r, hr⟩ := exists_primitiveRoot_units_zmod p
  exact ⟨r, (zpowers_eq_top_iff_isPrimitiveRoot r).mp hr⟩

private lemma units_sq_eq_one_iff {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) :
    a ^ 2 = 1 ↔ a = 1 ∨ a = -1 := by
  simp only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg, sq_eq_one_iff]

/-- For an odd prime `p` (`3 ≤ p`) and a primitive root `r : (ZMod p)ˣ`, the square `r ^ 2` has
multiplicative order `(p - 1) / 2`. -/
theorem orderOf_sq_of_zpowers_eq_top {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) : orderOf (r ^ 2) = (p - 1) / 2 := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hdvd2 : 2 ∣ p - 1 := Even.two_dvd (Nat.Odd.sub_odd hodd odd_one)
  have hord : orderOf r = p - 1 := (zpowers_eq_top_iff_orderOf_eq r).mp hr
  rw [orderOf_pow, hord, Nat.gcd_eq_right hdvd2]

/-- For an odd prime `p` (`3 ≤ p`) and a primitive root `r : (ZMod p)ˣ`, raising `r` to the power
`(p - 1) / 2` yields `-1`. -/
theorem pow_sub_one_div_two_of_zpowers_eq_top {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) : r ^ ((p - 1) / 2) = -1 := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hdvd2 : 2 ∣ p - 1 := Even.two_dvd (Nat.Odd.sub_odd hodd odd_one)
  have hord : orderOf r = p - 1 := (zpowers_eq_top_iff_orderOf_eq r).mp hr
  have hsq : (r ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd2, ← hord, pow_orderOf_eq_one]
  rcases (units_sq_eq_one_iff _).mp hsq with h1 | hneg1
  · exfalso
    have hlt : (p - 1) / 2 < orderOf r := by
      rw [hord]
      omega
    exact pow_ne_one_of_lt_orderOf (by omega) hlt h1
  · exact hneg1

/-- For an odd prime `p` (`3 ≤ p`) and any unit `a : (ZMod p)ˣ`, `orderOf (a ^ 2)` divides
`(p - 1) / 2`. -/
theorem orderOf_sq_dvd_sub_one_div_two {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ) :
    orderOf (a ^ 2) ∣ (p - 1) / 2 := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hdvd2 : 2 ∣ p - 1 := Even.two_dvd (Nat.Odd.sub_odd hodd odd_one)
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [← pow_mul, Nat.mul_div_cancel' hdvd2, ← Nat.totient_prime hp,
    ← ZMod.card_units_eq_totient, pow_card_eq_one]

/-! ### 2. Affine/dihedral coset helpers and squared-slope quotient -/

private theorem conj_mem_dihedral_of_mem_affine {n : ℕ} {τ : Equiv.Perm (ZMod n)}
    (hτ : τ ∈ affinePermSubgroup n) {δ : Equiv.Perm (ZMod n)}
    (hδ : δ ∈ dihedralPermSubgroup n) :
    τ * δ * τ⁻¹ ∈ dihedralPermSubgroup n ∧ τ⁻¹ * δ * τ ∈ dihedralPermSubgroup n := by
  have hnorm := dihedralPermSubgroup_normal_affinePermSubgroup n
  have hsub : (⟨δ, dihedralPermSubgroup_le_affinePermSubgroup n hδ⟩ : affinePermSubgroup n) ∈
      (dihedralPermSubgroup n).subgroupOf (affinePermSubgroup n) := hδ
  refine ⟨hnorm.conj_mem _ hsub ⟨τ, hτ⟩, ?_⟩
  have h := hnorm.conj_mem _ hsub ⟨τ⁻¹, inv_mem hτ⟩
  rw [Subgroup.mem_subgroupOf] at h
  simpa using h

/-- For a prime `p` and a primitive root `r : (ZMod p)ˣ`, `affinePermSubgroup p` is generated by
`linPerm r` and `shiftPerm p`. -/
theorem affinePermSubgroup_eq_closure_linPerm_shiftPerm {p : ℕ} [Fact p.Prime] {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) :
    affinePermSubgroup p = Subgroup.closure {linPerm r, shiftPerm p} := by
  apply le_antisymm
  · intro σ hσ
    obtain ⟨a, b, rfl⟩ := mem_affinePermSubgroup_iff.mp hσ
    rw [affPerm_eq_shiftPerm_zpow_mul_linPerm]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hr ▸ Subgroup.mem_top a)
    have hshift : shiftPerm p ^ (ZMod.cast b : ℤ) ∈
        Subgroup.closure {linPerm r, shiftPerm p} :=
      zpow_mem (Subgroup.subset_closure (by simp)) _
    have hlin : linPerm a ∈ Subgroup.closure {linPerm r, shiftPerm p} := by
      rw [← hk, ← linPerm_zpow]
      exact zpow_mem (Subgroup.subset_closure (by simp)) k
    exact mul_mem hshift hlin
  · rw [Subgroup.closure_le]
    rintro σ (rfl | rfl)
    · exact linPerm_mem_affinePermSubgroup r
    · exact dihedralPermSubgroup_le_affinePermSubgroup p (shiftPerm_mem_dihedralPermSubgroup p)

/-- Product of two left cosets of `dihedralPermSubgroup n` when the second representative lies in
`affinePermSubgroup n`. -/
theorem leftCoset_dihedral_mul_leftCoset_dihedral {n : ℕ} (τ₁ : Equiv.Perm (ZMod n))
    {τ₂ : Equiv.Perm (ZMod n)} (hτ₂ : τ₂ ∈ affinePermSubgroup n) :
    ((fun δ ↦ τ₁ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) *
        ((fun δ ↦ τ₂ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) =
      (fun δ ↦ (τ₁ * τ₂) * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  ext x
  simp only [Set.mem_mul, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨δ₁, hδ₁, rfl⟩, _, ⟨δ₂, hδ₂, rfl⟩, rfl⟩
    have hconj := (conj_mem_dihedral_of_mem_affine hτ₂ hδ₁).2
    refine ⟨(τ₂⁻¹ * δ₁ * τ₂) * δ₂, mul_mem hconj hδ₂, ?_⟩
    simp [mul_assoc]
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨τ₁, ⟨1, one_mem _, mul_one _⟩, τ₂ * δ, ⟨δ, hδ, rfl⟩, ?_⟩
    simp [mul_assoc]

/-- For any `τ ∈ affinePermSubgroup n` and `1 ≤ k`, the `k`-fold product set of the left coset
`τ * D_n` equals the left coset `τ ^ k * D_n`. -/
theorem naryPow_leftCoset_dihedral {n : ℕ} {τ : Equiv.Perm (ZMod n)}
    (hτ : τ ∈ affinePermSubgroup n) {k : ℕ} (hk : 1 ≤ k) :
    ((fun δ ↦ τ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))).naryPow k =
      (fun δ ↦ τ ^ k * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Set.naryPow_one, pow_one]
  | succ m _ ih =>
    rw [Set.naryPow_add, Set.naryPow_one, ih, leftCoset_dihedral_mul_leftCoset_dihedral (τ ^ m) hτ,
      ← pow_succ]

/-- Every left coset `affPerm a b * D_n` coincides with the linear left coset `linPerm a * D_n`. -/
theorem leftCoset_dihedral_affPerm {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) :
    (fun δ ↦ affPerm a b * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) =
      (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  have hs : shiftPerm n ^ (ZMod.cast b : ℤ) ∈ dihedralPermSubgroup n :=
    zpow_mem (shiftPerm_mem_dihedralPermSubgroup n) _
  have hconj := (conj_mem_dihedral_of_mem_affine (linPerm_mem_affinePermSubgroup a) hs).2
  have hfac : affPerm a b =
      linPerm a * ((linPerm a)⁻¹ * shiftPerm n ^ (ZMod.cast b : ℤ) * linPerm a) := by
    rw [affPerm_eq_shiftPerm_zpow_mul_linPerm]
    simp [mul_assoc]
  ext σ
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨((linPerm a)⁻¹ * shiftPerm n ^ (ZMod.cast b : ℤ) * linPerm a) * δ,
      mul_mem hconj hδ, ?_⟩
    simp only [hfac, mul_assoc]
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨((linPerm a)⁻¹ * shiftPerm n ^ (ZMod.cast b : ℤ) * linPerm a)⁻¹ * δ,
      mul_mem (inv_mem hconj) hδ, ?_⟩
    rw [hfac, mul_assoc, mul_inv_cancel_left]

/-- The slope homomorphism `affinePermSubgroup n →* (ZMod n)ˣ` sending `affPerm a b` to `a`. -/
@[expose] noncomputable def slopeHom (n : ℕ) : affinePermSubgroup n →* (ZMod n)ˣ :=
  SemidirectProduct.rightHom.comp (affineGroupMulEquiv n).symm.toMonoidHom

/-- Definitional formula for `slopeHom`. -/
theorem slopeHom_def (n : ℕ) :
    slopeHom n = SemidirectProduct.rightHom.comp (affineGroupMulEquiv n).symm.toMonoidHom :=
  rfl

@[simp]
theorem slopeHom_affPerm {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) :
    slopeHom n ⟨affPerm a b, affPerm_mem_affinePermSubgroup a b⟩ = a := by
  rw [slopeHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, affineGroupMulEquiv_symm_apply]
  rfl

@[simp]
theorem slopeHom_linPerm {n : ℕ} (a : (ZMod n)ˣ) :
    slopeHom n ⟨linPerm a, linPerm_mem_affinePermSubgroup a⟩ = a := by
  change slopeHom n ⟨affPerm a 0, affPerm_mem_affinePermSubgroup a 0⟩ = a
  exact slopeHom_affPerm a 0

private theorem eq_affPerm_slopeHom {n : ℕ} (σ : affinePermSubgroup n) :
    ∃ b : ZMod n, (σ : Equiv.Perm (ZMod n)) = affPerm (slopeHom n σ) b := by
  let g := (affineGroupMulEquiv n).symm σ
  refine ⟨g.left.toAdd, ?_⟩
  have h := congrArg Subtype.val ((affineGroupMulEquiv n).apply_symm_apply σ)
  rw [coe_affineGroupMulEquiv_apply] at h
  exact h.symm

/-- The squared-slope homomorphism `affinePermSubgroup n →* (ZMod n)ˣ` sending `affPerm a b` to
`a ^ 2`. -/
@[expose] noncomputable def sqSlopeHom (n : ℕ) : affinePermSubgroup n →* (ZMod n)ˣ :=
  (powMonoidHom 2).comp (slopeHom n)

/-- Definitional formula for `sqSlopeHom`. -/
theorem sqSlopeHom_def (n : ℕ) :
    sqSlopeHom n = (powMonoidHom 2).comp (slopeHom n) :=
  rfl

@[simp]
theorem sqSlopeHom_affPerm {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) :
    sqSlopeHom n ⟨affPerm a b, affPerm_mem_affinePermSubgroup a b⟩ = a ^ 2 := by
  rw [sqSlopeHom_def, MonoidHom.comp_apply, slopeHom_affPerm, powMonoidHom_apply]

@[simp]
theorem sqSlopeHom_linPerm {n : ℕ} (a : (ZMod n)ˣ) :
    sqSlopeHom n ⟨linPerm a, linPerm_mem_affinePermSubgroup a⟩ = a ^ 2 := by
  change sqSlopeHom n ⟨affPerm a 0, affPerm_mem_affinePermSubgroup a 0⟩ = a ^ 2
  exact sqSlopeHom_affPerm a 0

/-- For any prime `p`, the kernel of `sqSlopeHom p` is `(dihedralPermSubgroup p).subgroupOf
(affinePermSubgroup p)`. -/
theorem sqSlopeHom_ker (p : ℕ) [Fact p.Prime] :
    (sqSlopeHom p).ker = (dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p) := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, sqSlopeHom_def, MonoidHom.comp_apply,
    powMonoidHom_apply, units_sq_eq_one_iff]
  obtain ⟨b, hb⟩ := eq_affPerm_slopeHom σ
  change slopeHom p σ = 1 ∨ slopeHom p σ = -1 ↔ (σ : Equiv.Perm (ZMod p)) ∈ dihedralPermSubgroup p
  rw [hb, affPerm_mem_dihedralPermSubgroup_iff]

/-- For a prime `p` and primitive root `r : (ZMod p)ˣ`, the range of `sqSlopeHom p` equals
`Subgroup.zpowers (r ^ 2)`. -/
theorem sqSlopeHom_range_of_zpowers_eq_top {p : ℕ} [Fact p.Prime] {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) :
    (sqSlopeHom p).range = Subgroup.zpowers (r ^ 2) := by
  apply le_antisymm
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hr ▸ Subgroup.mem_top (slopeHom p σ))
    rw [sqSlopeHom_def, MonoidHom.comp_apply, powMonoidHom_apply, ← hk,
      ← zpow_natCast (r ^ k) 2, ← zpow_mul, mul_comm k _, zpow_mul, zpow_natCast]
    exact Subgroup.zpow_mem (Subgroup.zpowers (r ^ 2)) (Subgroup.mem_zpowers (r ^ 2)) k
  · rw [Subgroup.zpowers_le]
    refine ⟨⟨linPerm r, linPerm_mem_affinePermSubgroup r⟩, ?_⟩
    exact sqSlopeHom_linPerm r

private theorem sqSlopeHom_inclusion_refl_range {p : ℕ} [Fact p.Prime] {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) :
    ((sqSlopeHom p).comp (Subgroup.inclusion (le_refl (affinePermSubgroup p)))).range =
      Subgroup.zpowers (r ^ 2) := by
  have hincl : Subgroup.inclusion (le_refl (affinePermSubgroup p)) = MonoidHom.id _ := rfl
  rw [hincl, MonoidHom.comp_id]
  exact sqSlopeHom_range_of_zpowers_eq_top hr

/-- Any subgroup `Htilde ≤ affinePermSubgroup n` normalizes `dihedralPermSubgroup n`. -/
theorem dihedralPermSubgroup_normal_of_le_affine {n : ℕ}
    {Htilde : Subgroup (Equiv.Perm (ZMod n))} (hle : Htilde ≤ affinePermSubgroup n) :
    ((dihedralPermSubgroup n).subgroupOf Htilde).Normal where
  conj_mem := by
    rintro ⟨δ, hδH⟩ hδD ⟨g, hgH⟩
    rw [Subgroup.mem_subgroupOf] at hδD ⊢
    exact (conj_mem_dihedral_of_mem_affine (hle hgH) hδD).1

/-- Normality of `dihedralPermSubgroup n` inside `affinePermSubgroup n` as a typeclass
instance. -/
instance instNormalDihedralSubgroupOfAffine (n : ℕ) :
    ((dihedralPermSubgroup n).subgroupOf (affinePermSubgroup n)).Normal :=
  dihedralPermSubgroup_normal_affinePermSubgroup n

/-- The subgroup generated by `linPerm a` and `dihedralPermSubgroup n` is contained in
`affinePermSubgroup n`. -/
theorem closure_insert_linPerm_dihedral_le_affine {n : ℕ} (a : (ZMod n)ˣ) :
    Subgroup.closure
        (insert (linPerm a) (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) ≤
      affinePermSubgroup n := by
  rw [Subgroup.closure_le]
  rintro σ (rfl | hσ)
  · exact linPerm_mem_affinePermSubgroup a
  · exact dihedralPermSubgroup_le_affinePermSubgroup n hσ

/-- Normality of `dihedralPermSubgroup n` inside `⟨linPerm a, D_n⟩` as a typeclass instance. -/
instance instNormalDihedralSubgroupOfClosureLinPerm (n : ℕ) (a : (ZMod n)ˣ) :
    ((dihedralPermSubgroup n).subgroupOf
      (Subgroup.closure
        (insert (linPerm a) (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))))).Normal :=
  dihedralPermSubgroup_normal_of_le_affine (closure_insert_linPerm_dihedral_le_affine a)

private noncomputable def quotientZModEquivOfSqSlope {p : ℕ} [Fact p.Prime]
    {Htilde : Subgroup (Equiv.Perm (ZMod p))} (hle : Htilde ≤ affinePermSubgroup p)
    [hnorm : ((dihedralPermSubgroup p).subgroupOf Htilde).Normal]
    {a : (ZMod p)ˣ} (_ha : linPerm a ∈ Htilde)
    (hrange : ((sqSlopeHom p).comp (Subgroup.inclusion hle)).range = Subgroup.zpowers (a ^ 2))
    {m : ℕ} (hm : orderOf (a ^ 2) = m) :
    (Htilde ⧸ (dihedralPermSubgroup p).subgroupOf Htilde) ≃* Multiplicative (ZMod m) :=
  let φ : Htilde →* (ZMod p)ˣ := (sqSlopeHom p).comp (Subgroup.inclusion hle)
  have hker : φ.ker = (dihedralPermSubgroup p).subgroupOf Htilde := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, sqSlopeHom_ker,
      Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    rfl
  let g : Subgroup.zpowers (a ^ 2) := ⟨a ^ 2, Subgroup.mem_zpowers (a ^ 2)⟩
  have hg : ∀ x : Subgroup.zpowers (a ^ 2), x ∈ Subgroup.zpowers g := fun ⟨x, hx⟩ ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩
  have hcard : Nat.card (Subgroup.zpowers (a ^ 2)) = m := (Nat.card_zpowers (a ^ 2)).trans hm
  ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivRange φ)).trans
    ((MulEquiv.subgroupCongr hrange).trans (zmodMulEquivOfGenerator hg hcard).symm)

private theorem quotientZModEquivOfSqSlope_mk {p : ℕ} [Fact p.Prime]
    {Htilde : Subgroup (Equiv.Perm (ZMod p))} (hle : Htilde ≤ affinePermSubgroup p)
    [hnorm : ((dihedralPermSubgroup p).subgroupOf Htilde).Normal]
    {a : (ZMod p)ˣ} (ha : linPerm a ∈ Htilde)
    (hrange : ((sqSlopeHom p).comp (Subgroup.inclusion hle)).range = Subgroup.zpowers (a ^ 2))
    {m : ℕ} (hm : orderOf (a ^ 2) = m) :
    quotientZModEquivOfSqSlope hle ha hrange hm
        (QuotientGroup.mk' ((dihedralPermSubgroup p).subgroupOf Htilde) ⟨linPerm a, ha⟩) =
      Multiplicative.ofAdd 1 := by
  dsimp only [quotientZModEquivOfSqSlope]
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.trans_apply,
    QuotientGroup.mk'_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  have h1 : (QuotientGroup.quotientKerEquivRange ((sqSlopeHom p).comp (Subgroup.inclusion hle)))
      (QuotientGroup.mk ⟨linPerm a, ha⟩) =
      ⟨a ^ 2, ⟨⟨linPerm a, ha⟩, sqSlopeHom_linPerm a⟩⟩ := by
    apply Subtype.ext
    exact sqSlopeHom_linPerm a
  rw [h1]
  have h2 : (MulEquiv.subgroupCongr hrange) ⟨a ^ 2, ⟨⟨linPerm a, ha⟩, sqSlopeHom_linPerm a⟩⟩ =
      ⟨a ^ 2, Subgroup.mem_zpowers (a ^ 2)⟩ := by
    apply Subtype.ext
    rfl
  rw [h2, zmodMulEquivOfGenerator_symm_apply_generator]

private theorem iUnion_naryPow_leftCoset_eq_of_mulEquiv_zmod {n : ℕ}
    {Htilde : Subgroup (Equiv.Perm (ZMod n))} (hDle : dihedralPermSubgroup n ≤ Htilde)
    [hnorm : ((dihedralPermSubgroup n).subgroupOf Htilde).Normal]
    {b : Equiv.Perm (ZMod n)} (hb : b ∈ Htilde) (hb_aff : b ∈ affinePermSubgroup n)
    {m : ℕ} (hm : 1 ≤ m)
    (e : (Htilde ⧸ (dihedralPermSubgroup n).subgroupOf Htilde) ≃* Multiplicative (ZMod m))
    (he : e (QuotientGroup.mk' ((dihedralPermSubgroup n).subgroupOf Htilde) ⟨b, hb⟩) =
      Multiplicative.ofAdd 1) :
    (⋃ i ∈ Finset.Icc 1 m,
      (((fun δ ↦ b * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))).naryPow i)) =
      (Htilde : Set (Equiv.Perm (ZMod n))) := by
  ext σ
  simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, SetLike.mem_coe]
  constructor
  · rintro ⟨i, ⟨hi1, _⟩, hσ⟩
    rw [naryPow_leftCoset_dihedral hb_aff hi1] at hσ
    obtain ⟨δ, hδ, rfl⟩ := hσ
    exact mul_mem (pow_mem hb i) (hDle hδ)
  · intro hσ
    have hq : e (QuotientGroup.mk' ((dihedralPermSubgroup n).subgroupOf Htilde) ⟨σ, hσ⟩) ∈
        Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod m)) := by
      have hz : ((e (QuotientGroup.mk' ((dihedralPermSubgroup n).subgroupOf Htilde)
          ⟨σ, hσ⟩)).toAdd : ZMod m) =
          (((e (QuotientGroup.mk' ((dihedralPermSubgroup n).subgroupOf Htilde)
            ⟨σ, hσ⟩)).toAdd.val : ℕ) : ℤ) • (1 : ZMod m) := by
        have : NeZero m := ⟨by omega⟩
        simp [zsmul_eq_mul]
      refine Subgroup.mem_zpowers_iff.mpr
        ⟨((e (QuotientGroup.mk' ((dihedralPermSubgroup n).subgroupOf Htilde)
          ⟨σ, hσ⟩)).toAdd.val : ℕ), ?_⟩
      exact congrArg Multiplicative.ofAdd hz.symm
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hq
    have _ : NeZero m := ⟨by omega⟩
    let u : ZMod m := (k : ZMod m)
    let i : ℕ := if u.val = 0 then m else u.val
    have hi1 : 1 ≤ i := by
      dsimp [i]
      split_ifs <;> omega
    have hi2 : i ≤ m := by
      dsimp [i]
      split_ifs with h0
      · exact le_rfl
      · exact (ZMod.val_lt u).le
    have hiu : (i : ZMod m) = u := by
      dsimp [i]
      split_ifs with h0
      · rw [← ZMod.natCast_zmod_val u, h0, Nat.cast_zero, ZMod.natCast_self]
      · exact ZMod.natCast_zmod_val u
    have hmk : QuotientGroup.mk' ((dihedralPermSubgroup n).subgroupOf Htilde) ⟨σ, hσ⟩ =
        QuotientGroup.mk' ((dihedralPermSubgroup n).subgroupOf Htilde)
          ⟨b ^ i, pow_mem hb i⟩ := by
      apply e.injective
      have hsub : (⟨b ^ i, pow_mem hb i⟩ : Htilde) = ⟨b, hb⟩ ^ i := Subtype.ext rfl
      have hpow_mk : QuotientGroup.mk' ((dihedralPermSubgroup n).subgroupOf Htilde)
          ⟨b ^ i, pow_mem hb i⟩ =
          (QuotientGroup.mk' ((dihedralPermSubgroup n).subgroupOf Htilde) ⟨b, hb⟩) ^ i := by
        rw [← map_pow, hsub]
      rw [hpow_mk, map_pow, he, ← hk]
      have heq1 : (Multiplicative.ofAdd (1 : ZMod m)) ^ k =
          Multiplicative.ofAdd (k : ZMod m) := by
        change Multiplicative.ofAdd (k • (1 : ZMod m)) = _
        simp [zsmul_eq_mul]
      have heq2 : (Multiplicative.ofAdd (1 : ZMod m)) ^ i =
          Multiplicative.ofAdd (i : ZMod m) := by
        change Multiplicative.ofAdd (i • (1 : ZMod m)) = _
        simp [nsmul_eq_mul]
      rw [heq1, heq2, hiu]
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hmk
    have hmemD : (b ^ i)⁻¹ * σ ∈ dihedralPermSubgroup n := by
      have hinv : (⟨σ, hσ⟩⁻¹ * ⟨b ^ i, pow_mem hb i⟩)⁻¹ ∈
          (dihedralPermSubgroup n).subgroupOf Htilde := inv_mem hmk
      rw [Subgroup.mem_subgroupOf] at hinv
      simpa [mul_inv_rev] using hinv
    refine ⟨i, ⟨hi1, hi2⟩, ?_⟩
    rw [naryPow_leftCoset_dihedral hb_aff hi1]
    exact ⟨(b ^ i)⁻¹ * σ, hmemD, mul_inv_cancel_left _ _⟩

/-! ### 3. Panmagic/dihedral dichotomy and primitive-root normal form -/

/-- Over a prime `p`, a unit `a : (ZMod p)ˣ` is panmagic if and only if `a ≠ 1` and `a ≠ -1`. -/
theorem isPanmagicUnit_iff_ne_one_and_ne_neg_one {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) :
    IsPanmagicUnit a ↔ a ≠ 1 ∧ a ≠ -1 := by
  simp only [isPanmagicUnit_iff, isUnit_iff_ne_zero, sub_ne_zero, add_eq_zero_iff_eq_neg,
    ne_eq, Units.ext_iff, Units.val_one, Units.val_neg]

/-- Over a prime `p`, a unit `a : (ZMod p)ˣ` is panmagic if and only if `a ^ 2 ≠ 1`. -/
theorem isPanmagicUnit_iff_sq_ne_one {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) :
    IsPanmagicUnit a ↔ a ^ 2 ≠ 1 := by
  simp only [isPanmagicUnit_iff_ne_one_and_ne_neg_one, ne_eq, units_sq_eq_one_iff]
  tauto

/-- Over a prime `p`, every unit `a : (ZMod p)ˣ` is either panmagic or dihedral. -/
theorem isPanmagicUnit_or_isDihedralUnit {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) :
    IsPanmagicUnit a ∨ IsDihedralUnit a := by
  rw [isPanmagicUnit_iff_ne_one_and_ne_neg_one, isDihedralUnit_iff]
  tauto

/-- For `2 ≤ n` (`[NeZero n]`), no dihedral permutation is panmagic. -/
theorem not_isPanmagicPerm_of_mem_dihedralPermSubgroup {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {σ : Equiv.Perm (ZMod n)} (hσ : σ ∈ dihedralPermSubgroup n) : ¬ IsPanmagicPerm σ := by
  intro hpan
  obtain ⟨hinjSub, hinjAdd⟩ := (isPanmagicPerm_iff_injective_sub_add σ).mp hpan
  have h10 : (1 : ZMod n) ≠ 0 := by
    rw [ne_eq, ZMod.one_eq_zero_iff]
    omega
  rcases (isDihedralPerm_iff_sub_or_add_const σ).mp hσ with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact h10 (hinjSub ((hc 1).trans (hc 0).symm))
  · exact h10 (hinjAdd ((hc 1).trans (hc 0).symm))

/-- Multiplying a linear permutation on the right by a dihedral permutation preserves panmagicness:
`IsPanmagicPerm (linPerm a * δ) ↔ IsPanmagicUnit a`. -/
theorem isPanmagicPerm_linPerm_mul_of_mem_dihedral {n : ℕ} [NeZero n] (a : (ZMod n)ˣ)
    {δ : Equiv.Perm (ZMod n)} (hδ : δ ∈ dihedralPermSubgroup n) :
    IsPanmagicPerm (linPerm a * δ) ↔ IsPanmagicUnit a := by
  rw [isPanmagicPerm_def, permMatrix_mul, isPanmagic_mul_permMatrix_iff hδ, ← isPanmagicPerm_def,
    linPerm_def, isPanmagicPerm_affPerm_iff]

/-- If `(ZMod p)ˣ` admits a panmagic unit for a prime `p`, then `5 ≤ p`. -/
theorem five_le_of_isPanmagicUnit {p : ℕ} [Fact p.Prime] {a : (ZMod p)ˣ} (ha : IsPanmagicUnit a) :
    5 ≤ p := by
  have hp : p.Prime := Fact.out
  by_contra hlt
  have hdvd : 2 ∣ p ∨ 3 ∣ p := by
    have h2 : p = 2 ∨ p = 3 ∨ p = 4 := by
      have := hp.two_le
      omega
    rcases h2 with rfl | rfl | rfl
    · exact Or.inl (dvd_refl 2)
    · exact Or.inr (dvd_refl 3)
    · exact absurd hp (by decide)
  exact not_isPanmagicUnit_of_dvd hp.ne_zero hdvd a ha

/-- If an affine permutation over a prime `p` is panmagic, then `5 ≤ p`. -/
theorem five_le_of_isPanmagicPerm_of_mem_affinePermSubgroup {p : ℕ} [Fact p.Prime]
    {σ : Equiv.Perm (ZMod p)} (hσ : σ ∈ affinePermSubgroup p) (hpan : IsPanmagicPerm σ) :
    5 ≤ p := by
  obtain ⟨a, b, rfl⟩ := mem_affinePermSubgroup_iff.mp hσ
  exact five_le_of_isPanmagicUnit ((isPanmagicPerm_affPerm_iff a b).mp hpan)

/-- An affine permutation over a prime `p` is panmagic if and only if it is not dihedral. -/
theorem isPanmagicPerm_iff_not_mem_dihedralPermSubgroup_of_mem_affine {p : ℕ} [Fact p.Prime]
    {σ : Equiv.Perm (ZMod p)} (hσ : σ ∈ affinePermSubgroup p) :
    IsPanmagicPerm σ ↔ σ ∉ dihedralPermSubgroup p := by
  constructor
  · intro hpan hD
    exact not_isPanmagicPerm_of_mem_dihedralPermSubgroup (Fact.out : p.Prime).two_le hD hpan
  · intro hnD
    obtain ⟨a, b, rfl⟩ := mem_affinePermSubgroup_iff.mp hσ
    rw [affPerm_mem_dihedralPermSubgroup_iff] at hnD
    rw [isPanmagicPerm_affPerm_iff, isPanmagicUnit_iff_ne_one_and_ne_neg_one]
    tauto

/-- Every affine permutation over a prime `p` has the form `linPerm r ^ i * shiftPerm p ^ j` for
any primitive root `r : (ZMod p)ˣ`. -/
theorem eq_linPerm_pow_mul_shiftPerm_pow_of_mem_affine {p : ℕ} [Fact p.Prime] {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) {σ : Equiv.Perm (ZMod p)} (hσ : σ ∈ affinePermSubgroup p) :
    ∃ i j : ℕ, σ = linPerm r ^ i * shiftPerm p ^ j := by
  obtain ⟨a, b, rfl⟩ := mem_affinePermSubgroup_iff.mp hσ
  have ha_mem : a ∈ Submonoid.powers r := mem_powers_iff_mem_zpowers.mpr (hr ▸ Subgroup.mem_top a)
  obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff a r).mp ha_mem
  refine ⟨i, (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * b).val, ?_⟩
  ext x
  rw [linPerm_pow, hi, Equiv.Perm.mul_apply, shiftPerm_pow_apply, linPerm_apply, affPerm_apply,
    ZMod.natCast_zmod_val, mul_add, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_mul]

/-- **Panmagic/dihedral dichotomy and primitive-root normal form**: for any prime `p` and
primitive root `r : (ZMod p)ˣ`, every affine permutation `σ ∈ affinePermSubgroup p` is either
panmagic or dihedral, and equals `linPerm r ^ i * shiftPerm p ^ j` for some `i j : ℕ`. -/
theorem isPanmagicPerm_or_mem_dihedral_and_eq_linPerm_pow_mul_shiftPerm_pow {p : ℕ} [Fact p.Prime]
    {r : (ZMod p)ˣ} (hr : Subgroup.zpowers r = ⊤) {σ : Equiv.Perm (ZMod p)}
    (hσ : σ ∈ affinePermSubgroup p) :
    (IsPanmagicPerm σ ∨ σ ∈ dihedralPermSubgroup p) ∧
      ∃ i j : ℕ, σ = linPerm r ^ i * shiftPerm p ^ j := by
  refine ⟨?_, eq_linPerm_pow_mul_shiftPerm_pow_of_mem_affine hr hσ⟩
  rw [isPanmagicPerm_iff_not_mem_dihedralPermSubgroup_of_mem_affine hσ]
  exact em' (σ ∈ dihedralPermSubgroup p)

/-- Exclusive panmagic/dihedral dichotomy with primitive-root normal form in `affinePermSubgroup p`.
-/
theorem isPanmagicPerm_xor_mem_dihedral_and_eq_linPerm_pow_mul_shiftPerm_pow {p : ℕ} [Fact p.Prime]
    {r : (ZMod p)ˣ} (hr : Subgroup.zpowers r = ⊤) {σ : Equiv.Perm (ZMod p)}
    (hσ : σ ∈ affinePermSubgroup p) :
    Xor (IsPanmagicPerm σ) (σ ∈ dihedralPermSubgroup p) ∧
      ∃ i j : ℕ, σ = linPerm r ^ i * shiftPerm p ^ j := by
  refine ⟨?_, eq_linPerm_pow_mul_shiftPerm_pow_of_mem_affine hr hσ⟩
  by_cases hD : σ ∈ dihedralPermSubgroup p
  · exact Or.inr ⟨hD, not_isPanmagicPerm_of_mem_dihedralPermSubgroup (Fact.out : p.Prime).two_le hD⟩
  · exact Or.inl ⟨(isPanmagicPerm_iff_not_mem_dihedralPermSubgroup_of_mem_affine hσ).mpr hD, hD⟩

/-! ### 4. Global `(p + 1) / 2`-ary closure and quotient structure -/

private theorem three_le_half_add_one {p : ℕ} (hp5 : 5 ≤ p) : 3 ≤ (p + 1) / 2 := by
  omega

private theorem half_add_one_sub_one_of_odd {p : ℕ} (hp : Odd p) :
    (p + 1) / 2 - 1 = (p - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hp
  omega

private theorem two_mul_half_sub_one_of_odd {p : ℕ} (hp : Odd p) :
    2 * ((p - 1) / 2) = p - 1 := by
  obtain ⟨k, rfl⟩ := hp
  omega

/-- Explicit group isomorphism
`(affinePermSubgroup p ⧸ (dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p)) ≃*
Multiplicative (ZMod ((p - 1) / 2))` sending the coset of `linPerm r` to
`Multiplicative.ofAdd 1`. -/
noncomputable def affinePermQuotientMulEquiv {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {r : (ZMod p)ˣ} (hr : Subgroup.zpowers r = ⊤) :
    (affinePermSubgroup p ⧸ (dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p)) ≃*
      Multiplicative (ZMod ((p - 1) / 2)) :=
  quotientZModEquivOfSqSlope (le_refl (affinePermSubgroup p)) (linPerm_mem_affinePermSubgroup r)
    (sqSlopeHom_inclusion_refl_range hr) (orderOf_sq_of_zpowers_eq_top (by omega) hr)

theorem affinePermQuotientMulEquiv_mk_linPerm {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {r : (ZMod p)ˣ} (hr : Subgroup.zpowers r = ⊤) :
    affinePermQuotientMulEquiv hp5 hr
        (QuotientGroup.mk' ((dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p))
          ⟨linPerm r, linPerm_mem_affinePermSubgroup r⟩) =
      Multiplicative.ofAdd 1 := by
  rw [affinePermQuotientMulEquiv]
  exact quotientZModEquivOfSqSlope_mk (le_refl (affinePermSubgroup p))
    (linPerm_mem_affinePermSubgroup r) _ _

/-- In the global prime-dimension setup, for `1 ≤ i ≤ (p + 1) / 2 - 2`, every element of
`C.naryPow i` is panmagic. -/
theorem isPanmagicPerm_of_mem_naryPow_primitiveRoot {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {r : (ZMod p)ˣ} (hr : Subgroup.zpowers r = ⊤) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ (p + 1) / 2 - 2) {σ : Equiv.Perm (ZMod p)}
    (hσ : σ ∈ (((fun δ ↦ linPerm r * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).naryPow i)) :
    IsPanmagicPerm σ := by
  rw [naryPow_leftCoset_dihedral (linPerm_mem_affinePermSubgroup r) hi1] at hσ
  obtain ⟨δ, hδ, rfl⟩ := hσ
  rw [linPerm_pow, isPanmagicPerm_linPerm_mul_of_mem_dihedral (r ^ i) hδ,
    isPanmagicUnit_iff_sq_ne_one, ← pow_mul, mul_comm i 2]
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hord : orderOf r = p - 1 := (zpowers_eq_top_iff_orderOf_eq r).mp hr
  have h2i_lt : 2 * i < orderOf r := by
    rw [hord]
    obtain ⟨k, hk⟩ := hodd
    omega
  exact pow_ne_one_of_lt_orderOf (by omega) h2i_lt

/-- In the global prime-dimension setup, for every `1 ≤ i`, `C.naryPow i` is an `((p + 1) / 2)`-ary
subgroup of `Equiv.Perm (ZMod p)`. -/
theorem isNarySubgroup_naryPow_of_primitiveRoot {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {r : (ZMod p)ˣ} (hr : Subgroup.zpowers r = ⊤) {i : ℕ} (hi1 : 1 ≤ i) :
    (((fun δ ↦ linPerm r * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).naryPow i).IsNarySubgroup
      ((p + 1) / 2) := by
  rw [naryPow_leftCoset_dihedral (linPerm_mem_affinePermSubgroup r) hi1]
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpow : ∀ x ∈ affinePermSubgroup p, x ^ ((p + 1) / 2 - 1) ∈ dihedralPermSubgroup p := by
    intro x hx
    rw [half_add_one_sub_one_of_odd hodd]
    have hq : affinePermQuotientMulEquiv hp5 hr
        (QuotientGroup.mk' ((dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p))
          (⟨x, hx⟩ ^ ((p - 1) / 2))) = 1 := by
      rw [map_pow, map_pow]
      change Multiplicative.ofAdd (((p - 1) / 2 : ℕ) •
          (affinePermQuotientMulEquiv hp5 hr
            (QuotientGroup.mk' ((dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p))
              ⟨x, hx⟩)).toAdd) = Multiplicative.ofAdd 0
      congr 1
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have h1 := (affinePermQuotientMulEquiv hp5 hr).injective (hq.trans (map_one _).symm)
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    exact h1
  exact Subgroup.isNarySubgroup_leftCoset (dihedralPermSubgroup_le_affinePermSubgroup p)
    (three_le_half_add_one hp5 |>.trans' (by decide)) hpow
    (pow_mem (linPerm_mem_affinePermSubgroup r) i)

/-- In the global prime-dimension setup, for every `1 ≤ i`, `C.naryPow i` is closed under
`((p + 1) / 2)`-ary multiplication. -/
theorem isClosedUnderNaryMul_naryPow_of_primitiveRoot {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {r : (ZMod p)ˣ} (hr : Subgroup.zpowers r = ⊤) {i : ℕ} (hi1 : 1 ≤ i) :
    (((fun δ ↦ linPerm r * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).naryPow i).IsClosedUnderNaryMul
      ((p + 1) / 2) :=
  (isNarySubgroup_naryPow_of_primitiveRoot hp5 hr hi1).1

/-- In the global prime-dimension setup, `C.naryPow ((p + 1) / 2 - 1)` equals
`dihedralPermSubgroup p`. -/
theorem naryPow_half_sub_one_primitiveRoot {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {r : (ZMod p)ˣ} (hr : Subgroup.zpowers r = ⊤) :
    (((fun δ ↦ linPerm r * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).naryPow ((p + 1) / 2 - 1)) =
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))) := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hN1 : (p + 1) / 2 - 1 = (p - 1) / 2 := half_add_one_sub_one_of_odd hodd
  have hi1 : 1 ≤ (p + 1) / 2 - 1 := by omega
  rw [naryPow_leftCoset_dihedral (linPerm_mem_affinePermSubgroup r) hi1, hN1, linPerm_pow,
    pow_sub_one_div_two_of_zpowers_eq_top (by omega) hr]
  have hmem : linPerm (-1 : (ZMod p)ˣ) ∈ dihedralPermSubgroup p := by
    rw [linPerm_def, affPerm_mem_dihedralPermSubgroup_iff]
    exact Or.inr rfl
  ext σ
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    exact mul_mem hmem hδ
  · intro hσ
    exact ⟨(linPerm (-1 : (ZMod p)ˣ))⁻¹ * σ, mul_mem (inv_mem hmem) hσ, mul_inv_cancel_left _ _⟩

/-- For any prime `p` and primitive root `r : (ZMod p)ˣ`, `linPerm r` and
`dihedralPermSubgroup p` jointly generate `affinePermSubgroup p`. -/
theorem closure_insert_linPerm_dihedral_eq_affine {p : ℕ} [Fact p.Prime] {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) :
    Subgroup.closure (insert (linPerm r) (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))) =
      affinePermSubgroup p := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro σ (rfl | hσ)
    · exact linPerm_mem_affinePermSubgroup r
    · exact dihedralPermSubgroup_le_affinePermSubgroup p hσ
  · rw [affinePermSubgroup_eq_closure_linPerm_shiftPerm hr, Subgroup.closure_le]
    rintro σ (rfl | rfl)
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (shiftPerm_mem_dihedralPermSubgroup p))

/-- Global prime-dimension theorem: for prime `5 ≤ p` and primitive root `r : (ZMod p)ˣ`, with
`N = (p + 1) / 2` and `C = linPerm r * D_p`, the coset powers `C.naryPow i` (`1 ≤ i ≤ N - 2`)
consist of panmagic permutations and are closed under `N`-ary multiplication (and are `N`-ary
subgroups), `C.naryPow (N - 1) = D_p`, `⋃ i ∈ Finset.Icc 1 (N - 1), C.naryPow i = Aff(ZMod p)`,
`D_p` is normal in `Aff(ZMod p)`, and `Aff(ZMod p) ⧸ D_p ≃* Multiplicative (ZMod (N - 1))`. -/
theorem primeTheory {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) :
    let N := (p + 1) / 2
    let C : Set (Equiv.Perm (ZMod p)) :=
      (fun δ ↦ linPerm r * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))
    3 ≤ N ∧ N - 1 = (p - 1) / 2 ∧ 2 * (N - 1) = p - 1 ∧
      (∀ i, 1 ≤ i → i ≤ N - 2 →
        (∀ σ ∈ C.naryPow i, IsPanmagicPerm σ) ∧
          (C.naryPow i).IsClosedUnderNaryMul N ∧
          (C.naryPow i).IsNarySubgroup N) ∧
      C.naryPow (N - 1) = (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))) ∧
      Subgroup.closure
          (insert (linPerm r) (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))) =
        affinePermSubgroup p ∧
      (⋃ i ∈ Finset.Icc 1 (N - 1), C.naryPow i) =
        (affinePermSubgroup p : Set (Equiv.Perm (ZMod p))) ∧
      ((dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p)).Normal ∧
      Nonempty ((affinePermSubgroup p ⧸
        (dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p)) ≃*
          Multiplicative (ZMod (N - 1))) := by
  intro N C
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hN3 : 3 ≤ N := three_le_half_add_one hp5
  have hN1 : N - 1 = (p - 1) / 2 := half_add_one_sub_one_of_odd hodd
  have h2N1 : 2 * (N - 1) = p - 1 := by
    rw [hN1]
    exact two_mul_half_sub_one_of_odd hodd
  have hnorm : ((dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p)).Normal :=
    dihedralPermSubgroup_normal_affinePermSubgroup p
  let e : (affinePermSubgroup p ⧸
      (dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p)) ≃*
        Multiplicative (ZMod (N - 1)) :=
    quotientZModEquivOfSqSlope (le_refl (affinePermSubgroup p))
      (linPerm_mem_affinePermSubgroup r) (sqSlopeHom_inclusion_refl_range hr)
      ((orderOf_sq_of_zpowers_eq_top (by omega) hr).trans hN1.symm)
  have he : e (QuotientGroup.mk' ((dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p))
      ⟨linPerm r, linPerm_mem_affinePermSubgroup r⟩) = Multiplicative.ofAdd 1 :=
    quotientZModEquivOfSqSlope_mk (le_refl (affinePermSubgroup p))
      (linPerm_mem_affinePermSubgroup r) _ _
  refine ⟨hN3, hN1, h2N1, fun i hi1 hi2 ↦ ?_, naryPow_half_sub_one_primitiveRoot hp5 hr,
    closure_insert_linPerm_dihedral_eq_affine hr, ?_, hnorm, ⟨e⟩⟩
  · exact ⟨fun σ hσ ↦ isPanmagicPerm_of_mem_naryPow_primitiveRoot hp5 hr hi1 hi2 hσ,
      isClosedUnderNaryMul_naryPow_of_primitiveRoot hp5 hr hi1,
      isNarySubgroup_naryPow_of_primitiveRoot hp5 hr hi1⟩
  · exact iUnion_naryPow_leftCoset_eq_of_mulEquiv_zmod
      (dihedralPermSubgroup_le_affinePermSubgroup p) (linPerm_mem_affinePermSubgroup r)
      (linPerm_mem_affinePermSubgroup r) (by omega) e he

/-- For prime `5 ≤ p` and primitive root `r : (ZMod p)ˣ`, the generating coset `linPerm r * D_p`
is a strictly `((p + 1) / 2)`-ary subgroup with Post associate `D_p` and Post cover
`affinePermSubgroup p`. -/
theorem isStrictlyNary_leftCoset_primitiveRoot {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {r : (ZMod p)ˣ} (hr : Subgroup.zpowers r = ⊤) :
    let N := (p + 1) / 2
    let C : Set (Equiv.Perm (ZMod p)) :=
      (fun δ ↦ linPerm r * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))
    C.IsNarySubgroup N ∧ C.postAssociate N = (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))) ∧
      C.IsStrictlyNary N ∧ Set.postCover C = affinePermSubgroup p := by
  intro N C
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hN1 : N - 1 = (p - 1) / 2 := half_add_one_sub_one_of_odd hodd
  let e : (affinePermSubgroup p ⧸
      (dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p)) ≃*
        Multiplicative (ZMod (N - 1)) :=
    quotientZModEquivOfSqSlope (le_refl (affinePermSubgroup p))
      (linPerm_mem_affinePermSubgroup r) (sqSlopeHom_inclusion_refl_range hr)
      ((orderOf_sq_of_zpowers_eq_top (by omega) hr).trans hN1.symm)
  have he : (e (QuotientGroup.mk' ((dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p))
      ⟨linPerm r, linPerm_mem_affinePermSubgroup r⟩)).toAdd = 1 := by
    have hm := quotientZModEquivOfSqSlope_mk (le_refl (affinePermSubgroup p))
      (linPerm_mem_affinePermSubgroup r) (sqSlopeHom_inclusion_refl_range hr)
      ((orderOf_sq_of_zpowers_eq_top (by omega) hr).trans hN1.symm)
    exact congrArg Multiplicative.toAdd hm
  have hunit : IsUnit (e (QuotientGroup.mk'
      ((dihedralPermSubgroup p).subgroupOf (affinePermSubgroup p))
      ⟨linPerm r, linPerm_mem_affinePermSubgroup r⟩)).toAdd := by
    rw [he]
    exact isUnit_one
  exact Subgroup.isNarySubgroup_leftCoset_of_mulEquiv_zmod
    (dihedralPermSubgroup_le_affinePermSubgroup p) (three_le_half_add_one hp5 |>.trans' (by decide))
    e (linPerm_mem_affinePermSubgroup r) hunit

/-! ### 5. Arity step closure and uniqueness of strict arity -/

/-- Arity step closure for permutations: closure under `N`-ary multiplication (`2 ≤ N`) implies
closure under `(N + k * (N - 1))`-ary multiplication for every `k : ℕ`. -/
theorem isClosedUnderNaryMul_add_mul_sub_one_perm {n : ℕ} {C : Set (Equiv.Perm (ZMod n))}
    {N : ℕ} (hN : 2 ≤ N) (hC : C.IsClosedUnderNaryMul N) (k : ℕ) :
    C.IsClosedUnderNaryMul (N + k * (N - 1)) :=
  hC.add_mul_sub_one hN k

/-- Ternary-to-odd arity step: closure under `3`-ary multiplication implies closure under
`(3 + 2 * k)`-ary multiplication for every `k : ℕ`. -/
theorem isClosedUnderNaryMul_ternary_odd_perm {n : ℕ} {C : Set (Equiv.Perm (ZMod n))}
    (hC : C.IsClosedUnderNaryMul 3) (k : ℕ) : C.IsClosedUnderNaryMul (3 + 2 * k) := by
  simpa [mul_comm] using hC.add_mul_sub_one (by decide) k

/-- Strict arity is unique: a subset cannot be strictly `N₁`-ary and strictly `N₂`-ary for
`N₁ ≠ N₂`. -/
theorem isStrictlyNary_unique {G : Type*} [Monoid G] {C : Set G} {N₁ N₂ : ℕ}
    (h₁ : C.IsStrictlyNary N₁) (h₂ : C.IsStrictlyNary N₂) : N₁ = N₂ := by
  rcases lt_trichotomy N₁ N₂ with hlt | rfl | hgt
  · exact absurd h₁.isClosedUnderNaryMul (h₂.2.2 N₁ h₁.two_le hlt)
  · rfl
  · exact absurd h₂.isClosedUnderNaryMul (h₁.2.2 N₂ h₂.two_le hgt)

/-- In the global prime-dimension setup, each coset power `C.naryPow i` (`1 ≤ i`) is closed under
`(N + k * (N - 1))`-ary multiplication for every `k : ℕ`, where `N = (p + 1) / 2`. -/
theorem isClosedUnderNaryMul_naryPow_of_primeTheory {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {r : (ZMod p)ˣ} (hr : Subgroup.zpowers r = ⊤) {i : ℕ} (hi1 : 1 ≤ i) (k : ℕ) :
    let N := (p + 1) / 2
    (((fun δ ↦ linPerm r * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).naryPow i).IsClosedUnderNaryMul
      (N + k * (N - 1)) :=
  (isClosedUnderNaryMul_naryPow_of_primitiveRoot hp5 hr hi1).add_mul_sub_one
    (three_le_half_add_one hp5 |>.trans' (by decide)) k

/-! ### 6. Local strict-arity classification -/

/-- For a prime `p` and panmagic unit `a : (ZMod p)ˣ`, `3 ≤ orderOf (a ^ 2) + 1`. -/
theorem three_le_orderOf_sq_add_one {p : ℕ} [Fact p.Prime] {a : (ZMod p)ˣ}
    (ha : IsPanmagicUnit a) : 3 ≤ orderOf (a ^ 2) + 1 := by
  have hsq : a ^ 2 ≠ 1 := (isPanmagicUnit_iff_sq_ne_one a).mp ha
  have hpos : 0 < orderOf (a ^ 2) := orderOf_pos (a ^ 2)
  have hne1 : orderOf (a ^ 2) ≠ 1 := by
    intro h1
    have hpow := pow_orderOf_eq_one (a ^ 2)
    rw [h1, pow_one] at hpow
    exact hsq hpow
  omega

private theorem dihedral_le_closure_insert_linPerm {n : ℕ} (a : (ZMod n)ˣ) :
    dihedralPermSubgroup n ≤
      Subgroup.closure (insert (linPerm a) (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) :=
  fun _ hδ ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ hδ)

private theorem sqSlopeHom_closure_range {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) :
    ((sqSlopeHom p).comp (Subgroup.inclusion (closure_insert_linPerm_dihedral_le_affine a))).range =
      Subgroup.zpowers (a ^ 2) := by
  let hle := closure_insert_linPerm_dihedral_le_affine a
  apply le_antisymm
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    change sqSlopeHom p ⟨x, hle hx⟩ ∈ Subgroup.zpowers (a ^ 2)
    induction hx using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with rfl | huD
      · rw [sqSlopeHom_linPerm]
        exact Subgroup.mem_zpowers (a ^ 2)
      · have hker : (⟨u, hle (Subgroup.subset_closure (Set.mem_insert_of_mem _ huD))⟩ :
            affinePermSubgroup p) ∈ (sqSlopeHom p).ker := by
          rw [sqSlopeHom_ker, Subgroup.mem_subgroupOf]
          exact huD
        rw [MonoidHom.mem_ker] at hker
        change sqSlopeHom p ⟨u, _⟩ = 1 at hker
        rw [hker]
        exact one_mem _
    | one =>
      have h1 : (⟨1, hle (one_mem _)⟩ : affinePermSubgroup p) = 1 := Subtype.ext rfl
      rw [h1, map_one]
      exact one_mem _
    | mul u v hu hv ihu ihv =>
      have hmul : (⟨u * v, hle (mul_mem hu hv)⟩ : affinePermSubgroup p) =
          ⟨u, hle hu⟩ * ⟨v, hle hv⟩ := Subtype.ext rfl
      rw [hmul, map_mul]
      exact mul_mem ihu ihv
    | inv u hu ihu =>
      have hinv : (⟨u⁻¹, hle (inv_mem hu)⟩ : affinePermSubgroup p) = ⟨u, hle hu⟩⁻¹ :=
        Subtype.ext rfl
      rw [hinv, map_inv]
      exact inv_mem ihu
  · rw [Subgroup.zpowers_le]
    refine ⟨⟨linPerm a, Subgroup.subset_closure (Set.mem_insert _ _)⟩, ?_⟩
    exact sqSlopeHom_linPerm a

/-- Explicit quotient isomorphism for the Post cover `Subgroup.closure (insert (linPerm a) D_p)`
of a panmagic unit `a : (ZMod p)ˣ` (`p` prime), mapping the coset of `linPerm a` to
`Multiplicative.ofAdd 1`. -/
noncomputable def generatedAffineCosetQuotientMulEquiv {p : ℕ} [Fact p.Prime]
    (_hp5 : 5 ≤ p) {a : (ZMod p)ˣ} (_ha : IsPanmagicUnit a) :
    (Subgroup.closure (insert (linPerm a) (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))) ⧸
      (dihedralPermSubgroup p).subgroupOf
        (Subgroup.closure
          (insert (linPerm a) (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))))) ≃*
      Multiplicative (ZMod ((orderOf (a ^ 2) + 1) - 1)) :=
  quotientZModEquivOfSqSlope (closure_insert_linPerm_dihedral_le_affine a)
    (Subgroup.subset_closure (Set.mem_insert _ _)) (sqSlopeHom_closure_range a)
    (Nat.add_sub_cancel (orderOf (a ^ 2)) 1).symm

theorem generatedAffineCosetQuotientMulEquiv_mk_linPerm {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : (ZMod p)ˣ} (ha : IsPanmagicUnit a) :
    generatedAffineCosetQuotientMulEquiv hp5 ha
        (QuotientGroup.mk' ((dihedralPermSubgroup p).subgroupOf
          (Subgroup.closure (insert (linPerm a)
            (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))))))
          ⟨linPerm a, Subgroup.subset_closure (Set.mem_insert _ _)⟩) =
      Multiplicative.ofAdd 1 := by
  rw [generatedAffineCosetQuotientMulEquiv]
  exact quotientZModEquivOfSqSlope_mk (closure_insert_linPerm_dihedral_le_affine a)
    (Subgroup.subset_closure (Set.mem_insert _ _)) (sqSlopeHom_closure_range a)
    (Nat.add_sub_cancel (orderOf (a ^ 2)) 1).symm

/-- **Local strict-arity theorem**: for a prime `5 ≤ p` and a panmagic unit `a : (ZMod p)ˣ`, let
`N = orderOf (a ^ 2) + 1`, `C = linPerm a * D_p`, and `Htilde = ⟨linPerm a, D_p⟩`. Then `3 ≤ N`,
`C` consists of panmagic permutations, `C` is a strictly `N`-ary subgroup with Post associate `D_p`
and Post cover `Htilde`, `⋃ i ∈ Finset.Icc 1 (N - 1), C.naryPow i = Htilde`, `D_p` is normal in
`Htilde`, and `Htilde ⧸ D_p ≃* Multiplicative (ZMod (N - 1))`. -/
theorem primeStrictArity {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {a : (ZMod p)ˣ}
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
        Subgroup.closure (insert (linPerm a) (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))) ∧
      (⋃ i ∈ Finset.Icc 1 (N - 1), C.naryPow i) =
        (Subgroup.closure
          (insert (linPerm a) (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))) :
            Set (Equiv.Perm (ZMod p))) ∧
      ((dihedralPermSubgroup p).subgroupOf
        (Subgroup.closure
          (insert (linPerm a) (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))))).Normal ∧
      Nonempty ((Subgroup.closure
        (insert (linPerm a) (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))) ⧸
        (dihedralPermSubgroup p).subgroupOf
          (Subgroup.closure
            (insert (linPerm a) (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))))) ≃*
          Multiplicative (ZMod (N - 1))) := by
  intro N C
  have hN3 : 3 ≤ N := three_le_orderOf_sq_add_one ha
  let Htilde :=
    Subgroup.closure (insert (linPerm a) (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))))
  have hnorm : ((dihedralPermSubgroup p).subgroupOf Htilde).Normal :=
    dihedralPermSubgroup_normal_of_le_affine (closure_insert_linPerm_dihedral_le_affine a)
  have ha_mem : linPerm a ∈ Htilde := Subgroup.subset_closure (Set.mem_insert _ _)
  let e : (Htilde ⧸ (dihedralPermSubgroup p).subgroupOf Htilde) ≃*
      Multiplicative (ZMod (N - 1)) :=
    generatedAffineCosetQuotientMulEquiv hp5 ha
  have he : e (QuotientGroup.mk' ((dihedralPermSubgroup p).subgroupOf Htilde) ⟨linPerm a, ha_mem⟩) =
      Multiplicative.ofAdd 1 :=
    generatedAffineCosetQuotientMulEquiv_mk_linPerm hp5 ha
  have hunit : IsUnit (e (QuotientGroup.mk' ((dihedralPermSubgroup p).subgroupOf Htilde)
      ⟨linPerm a, ha_mem⟩)).toAdd := by
    rw [he]
    exact isUnit_one
  have hpost := Subgroup.isNarySubgroup_leftCoset_of_mulEquiv_zmod
    (dihedral_le_closure_insert_linPerm a) (by omega : 2 ≤ N) e ha_mem hunit
  have hpan : ∀ σ ∈ C, IsPanmagicPerm σ := by
    rintro σ ⟨δ, hδ, rfl⟩
    exact (isPanmagicPerm_linPerm_mul_of_mem_dihedral a hδ).mpr ha
  refine ⟨hN3, hpan, hpost.1, hpost.2.2.1, hpost.2.1, hpost.2.2.2, ?_, hnorm, ⟨e⟩⟩
  exact iUnion_naryPow_leftCoset_eq_of_mulEquiv_zmod (dihedral_le_closure_insert_linPerm a)
    ha_mem (linPerm_mem_affinePermSubgroup a) (by omega) e he

/-! ### 7. Existence of strictly `N`-ary affine panmagic cosets and witnesses -/

/-- A subset `C ⊆ Equiv.Perm (ZMod n)` (`[NeZero n]`) is an affine panmagic coset of
`dihedralPermSubgroup n` if it is a left coset `τ * D_n` for some `τ ∈ affinePermSubgroup n` and
consists entirely of panmagic permutations. -/
@[expose] def IsAffinePanmagicCoset (n : ℕ) [NeZero n]
    (C : Set (Equiv.Perm (ZMod n))) : Prop :=
  ∃ τ ∈ affinePermSubgroup n,
    C = (fun δ ↦ τ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) ∧
      ∀ σ ∈ C, IsPanmagicPerm σ

/-- Definitional unfolding of `IsAffinePanmagicCoset`. -/
theorem isAffinePanmagicCoset_def (n : ℕ) [NeZero n] (C : Set (Equiv.Perm (ZMod n))) :
    IsAffinePanmagicCoset n C =
      (∃ τ ∈ affinePermSubgroup n,
        C = (fun δ ↦ τ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) ∧
          ∀ σ ∈ C, IsPanmagicPerm σ) :=
  rfl

/-- Characterization of `IsAffinePanmagicCoset`. -/
theorem isAffinePanmagicCoset_iff (n : ℕ) [NeZero n] (C : Set (Equiv.Perm (ZMod n))) :
    IsAffinePanmagicCoset n C ↔
      ∃ τ ∈ affinePermSubgroup n,
        C = (fun δ ↦ τ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) ∧
          ∀ σ ∈ C, IsPanmagicPerm σ :=
  Iff.rfl

/-- A linear left coset `linPerm a * D_n` is an affine panmagic coset if and only if `a` is a
panmagic unit. -/
theorem isAffinePanmagicCoset_linPerm_iff {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    IsAffinePanmagicCoset n ((fun δ ↦ linPerm a * δ) ''
        (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) ↔ IsPanmagicUnit a := by
  constructor
  · rintro ⟨τ, _, heq, hpan⟩
    exact (isPanmagicPerm_linPerm_mul_of_mem_dihedral a (one_mem _)).mp
      (hpan (linPerm a * 1) ⟨1, one_mem _, rfl⟩)
  · intro ha
    refine ⟨linPerm a, linPerm_mem_affinePermSubgroup a, rfl, fun σ hσ ↦ ?_⟩
    obtain ⟨δ, hδ, rfl⟩ := hσ
    exact (isPanmagicPerm_linPerm_mul_of_mem_dihedral a hδ).mpr ha

/-- Characterization of `IsAffinePanmagicCoset n C` in terms of a linear coset `linPerm a * D_n`
with `IsPanmagicUnit a`. -/
theorem isAffinePanmagicCoset_iff_exists_linPerm {n : ℕ} [NeZero n]
    {C : Set (Equiv.Perm (ZMod n))} :
    IsAffinePanmagicCoset n C ↔
      ∃ a : (ZMod n)ˣ, IsPanmagicUnit a ∧
        C = (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  constructor
  · rintro ⟨τ, hτ, rfl, hpan⟩
    obtain ⟨a, b, rfl⟩ := mem_affinePermSubgroup_iff.mp hτ
    have hcos : (fun δ ↦ affPerm a b * δ) ''
          (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) =
        (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) :=
      leftCoset_dihedral_affPerm a b
    refine ⟨a, ?_, hcos⟩
    have haff : IsPanmagicPerm (affPerm a b) := hpan (affPerm a b * 1) ⟨1, one_mem _, mul_one _⟩
    exact (isPanmagicPerm_affPerm_iff a b).mp haff
  · rintro ⟨a, ha, rfl⟩
    exact (isAffinePanmagicCoset_linPerm_iff a).mpr ha

private theorem orderOf_pow_two_mul_of_primitiveRoot {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {N k : ℕ} (_hN : 3 ≤ N) (hp : p = 2 * (N - 1) * k + 1) {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) : orderOf ((r ^ k) ^ 2) = N - 1 := by
  have hk0 : 0 < k := by
    by_contra hk
    have hk' : k = 0 := by omega
    rw [hk', mul_zero, zero_add] at hp
    omega
  have hord2 : orderOf (r ^ 2) = (N - 1) * k := by
    rw [orderOf_sq_of_zpowers_eq_top (by omega) hr, hp, Nat.add_sub_cancel, mul_assoc,
      Nat.mul_div_right _ (by decide)]
  rw [← pow_mul, mul_comm k 2, pow_mul, orderOf_pow, hord2,
    Nat.gcd_eq_right (dvd_mul_left k (N - 1)), Nat.mul_div_cancel _ hk0]

/-- When `5 ≤ p` is prime, `3 ≤ N`, `p = 2 * (N - 1) * k + 1`, and `r : (ZMod p)ˣ` is a
primitive root, the coset `linPerm (r ^ k) * D_p` is an affine panmagic coset. -/
theorem isAffinePanmagicCoset_linPerm_pow_primitiveRoot {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {N k : ℕ} (hN : 3 ≤ N) (hp : p = 2 * (N - 1) * k + 1) {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) :
    IsAffinePanmagicCoset p ((fun δ ↦ linPerm (r ^ k) * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))) := by
  rw [isAffinePanmagicCoset_linPerm_iff, isPanmagicUnit_iff_sq_ne_one]
  intro hsq
  have hord := orderOf_pow_two_mul_of_primitiveRoot hp5 hN hp hr
  rw [hsq, orderOf_one] at hord
  omega

/-- When `5 ≤ p` is prime, `3 ≤ N`, `p = 2 * (N - 1) * k + 1`, and `r : (ZMod p)ˣ` is a
primitive root, the coset `linPerm (r ^ k) * D_p` is strictly `N`-ary. -/
theorem isStrictlyNary_linPerm_pow_primitiveRoot {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {N k : ℕ} (hN : 3 ≤ N) (hp : p = 2 * (N - 1) * k + 1) {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) :
    ((fun δ ↦ linPerm (r ^ k) * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary N := by
  have ha : IsPanmagicUnit (r ^ k) :=
    (isAffinePanmagicCoset_linPerm_iff (r ^ k)).mp
      (isAffinePanmagicCoset_linPerm_pow_primitiveRoot hp5 hN hp hr)
  have hord := orderOf_pow_two_mul_of_primitiveRoot hp5 hN hp hr
  have hstrict := (primeStrictArity hp5 ha).2.2.2.1
  rwa [hord, Nat.sub_add_cancel (by omega)] at hstrict

/-- Integer-exponent variant: when `5 ≤ p` is prime, `3 ≤ N`,
`(p : ℤ) = 2 * ((N : ℤ) - 1) * k + 1`, and `r : (ZMod p)ˣ` is a primitive root, the coset
`linPerm (r ^ k) * D_p` is an affine panmagic coset. -/
theorem isAffinePanmagicCoset_linPerm_zpow_primitiveRoot {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {N : ℕ} {k : ℤ} (hN : 3 ≤ N) (hp : (p : ℤ) = 2 * ((N : ℤ) - 1) * k + 1) {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) :
    IsAffinePanmagicCoset p ((fun δ ↦ linPerm (r ^ k) * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))) := by
  have hkpos : 0 < k := by nlinarith
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkpos.le
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Int.ofNat_sub (by omega)
  have hp_nat : p = 2 * (N - 1) * k.toNat + 1 := by
    zify
    rw [hN1, hk_eq]
    exact hp
  rw [← hk_eq, zpow_natCast]
  exact isAffinePanmagicCoset_linPerm_pow_primitiveRoot hp5 hN hp_nat hr

/-- Integer-exponent variant: when `5 ≤ p` is prime, `3 ≤ N`,
`(p : ℤ) = 2 * ((N : ℤ) - 1) * k + 1`, and `r : (ZMod p)ˣ` is a primitive root, the coset
`linPerm (r ^ k) * D_p` is strictly `N`-ary. -/
theorem isStrictlyNary_linPerm_zpow_primitiveRoot {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {N : ℕ} {k : ℤ} (hN : 3 ≤ N) (hp : (p : ℤ) = 2 * ((N : ℤ) - 1) * k + 1) {r : (ZMod p)ˣ}
    (hr : Subgroup.zpowers r = ⊤) :
    ((fun δ ↦ linPerm (r ^ k) * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary N := by
  have hkpos : 0 < k := by nlinarith
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkpos.le
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Int.ofNat_sub (by omega)
  have hp_nat : p = 2 * (N - 1) * k.toNat + 1 := by
    zify
    rw [hN1, hk_eq]
    exact hp
  rw [← hk_eq, zpow_natCast]
  exact isStrictlyNary_linPerm_pow_primitiveRoot hp5 hN hp_nat hr

/-- Natural-number existence criterion: for prime `5 ≤ p` and `3 ≤ N`, strictly `N`-ary affine
panmagic cosets of `D_p` exist if and only if `p = 2 * (N - 1) * k + 1` for some `0 < k : ℕ`. -/
theorem exists_isAffinePanmagicCoset_isStrictlyNary_iff_nat {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {N : ℕ} (hN : 3 ≤ N) :
    (∃ C : Set (Equiv.Perm (ZMod p)), IsAffinePanmagicCoset p C ∧ C.IsStrictlyNary N) ↔
      ∃ k : ℕ, 0 < k ∧ p = 2 * (N - 1) * k + 1 := by
  constructor
  · rintro ⟨C, hC, hstrict⟩
    obtain ⟨a, ha, rfl⟩ := isAffinePanmagicCoset_iff_exists_linPerm.mp hC
    have hstrict_a := (primeStrictArity hp5 ha).2.2.2.1
    have heq : N = orderOf (a ^ 2) + 1 := isStrictlyNary_unique hstrict hstrict_a
    have hdvd : N - 1 ∣ (p - 1) / 2 := by
      rw [heq, Nat.add_sub_cancel]
      exact orderOf_sq_dvd_sub_one_div_two (by omega) a
    obtain ⟨k, hk⟩ := hdvd
    have hp : p.Prime := Fact.out
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    have h2 : 2 * ((p - 1) / 2) = p - 1 := two_mul_half_sub_one_of_odd hodd
    have hp_eq : p = 2 * (N - 1) * k + 1 := by
      have : p - 1 = 2 * (N - 1) * k := by
        rw [← h2, hk]
        ring
      omega
    have hk0 : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this, mul_zero, zero_add] at hp_eq
      omega
    exact ⟨k, hk0, hp_eq⟩
  · rintro ⟨k, _, hp_eq⟩
    obtain ⟨r, hr⟩ := exists_primitiveRoot_units_zmod p
    refine ⟨_, isAffinePanmagicCoset_linPerm_pow_primitiveRoot hp5 hN hp_eq hr,
      isStrictlyNary_linPerm_pow_primitiveRoot hp5 hN hp_eq hr⟩

/-- Integer existence criterion: for prime `5 ≤ p` and `3 ≤ N`, strictly `N`-ary affine panmagic
cosets of `D_p` exist if and only if `(p : ℤ) = 2 * ((N : ℤ) - 1) * k + 1` for some `k : ℤ`. -/
theorem exists_isAffinePanmagicCoset_isStrictlyNary_iff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {N : ℕ} (hN : 3 ≤ N) :
    (∃ C : Set (Equiv.Perm (ZMod p)), IsAffinePanmagicCoset p C ∧ C.IsStrictlyNary N) ↔
      ∃ k : ℤ, (p : ℤ) = 2 * ((N : ℤ) - 1) * k + 1 := by
  rw [exists_isAffinePanmagicCoset_isStrictlyNary_iff_nat hp5 hN]
  constructor
  · rintro ⟨k, _, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Int.ofNat_sub (by omega)
    zify at hk
    rw [← hN1]
    exact hk
  · rintro ⟨k, hk⟩
    have hkpos : 0 < k := by nlinarith
    refine ⟨k.toNat, by omega, ?_⟩
    have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkpos.le
    have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Int.ofNat_sub (by omega)
    zify
    rw [hN1, hk_eq]
    exact hk

/-- Ternary specialization (`ℕ` form): strictly `3`-ary affine panmagic cosets of `D_p` exist if
and only if `p = 4 * k + 1` for some positive natural number `k`. -/
theorem exists_isAffinePanmagicCoset_isStrictlyNary_three_iff_nat {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) :
    (∃ C : Set (Equiv.Perm (ZMod p)), IsAffinePanmagicCoset p C ∧ C.IsStrictlyNary 3) ↔
      ∃ k : ℕ, 0 < k ∧ p = 4 * k + 1 := by
  simpa using exists_isAffinePanmagicCoset_isStrictlyNary_iff_nat hp5 (N := 3) (by decide)

/-- Ternary specialization (`ℤ` form): strictly `3`-ary affine panmagic cosets of `D_p` exist if
and only if `(p : ℤ) = 4 * k + 1` for some integer `k`. -/
theorem exists_isAffinePanmagicCoset_isStrictlyNary_three_iff {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) :
    (∃ C : Set (Equiv.Perm (ZMod p)), IsAffinePanmagicCoset p C ∧ C.IsStrictlyNary 3) ↔
      ∃ k : ℤ, (p : ℤ) = 4 * k + 1 := by
  have h := exists_isAffinePanmagicCoset_isStrictlyNary_iff hp5 (N := 3) (by decide)
  norm_num at h
  exact h

/-! ### 8. Concrete nontrivial witnesses at `p = 5` and `p = 13` -/

private lemma orderOf_two_zmod_five :
    orderOf (ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) = 4 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
  interval_cases m
  · exact absurd hpow (by decide)
  · exact absurd hpow (by decide)
  · exact absurd hpow (by decide)

private lemma orderOf_two_zmod_thirteen :
    orderOf (ZMod.unitOfCoprime 2 (by decide) : (ZMod 13)ˣ) = 12 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
  interval_cases m
  · exact absurd hpow (by decide)
  · exact absurd hpow (by decide)
  · exact absurd hpow (by decide)
  · exact absurd hpow (by decide)
  · exact absurd hpow (by decide)
  · exact absurd hpow (by decide)
  · exact absurd hpow (by decide)
  · exact absurd hpow (by decide)
  · exact absurd hpow (by decide)
  · exact absurd hpow (by decide)
  · exact absurd hpow (by decide)

private lemma zpowers_two_zmod_five_eq_top :
    Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) = ⊤ := by
  have hord := orderOf_two_zmod_five
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (zpowers_eq_top_iff_orderOf_eq _).mpr hord

private lemma zpowers_two_zmod_thirteen_eq_top :
    Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide) : (ZMod 13)ˣ) = ⊤ := by
  have hord := orderOf_two_zmod_thirteen
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact (zpowers_eq_top_iff_orderOf_eq _).mpr hord

/-- Witness at `p = 5`: `r = 2` is a primitive root modulo `5`, so `linPerm 2 * D_5` is a
strictly `3`-ary affine panmagic coset with Post cover `affinePermSubgroup 5`. -/
theorem witness_primeTheory_five :
    let r : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
    let C : Set (Equiv.Perm (ZMod 5)) :=
      (fun δ ↦ linPerm r * δ) '' (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5)))
    IsAffinePanmagicCoset 5 C ∧ C.IsStrictlyNary 3 ∧ Set.postCover C = affinePermSubgroup 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hr := zpowers_two_zmod_five_eq_top
  refine ⟨?_, ?_⟩
  · simpa only [pow_one] using isAffinePanmagicCoset_linPerm_pow_primitiveRoot
      (p := 5) (N := 3) (k := 1) (by decide) (by decide) (by decide) hr
  · have hst := isStrictlyNary_leftCoset_primitiveRoot (p := 5) (by decide) hr
    exact ⟨hst.2.2.1, hst.2.2.2⟩

/-- Non-degenerate witness at `p = 13, N = 4`: `r = 2` is a primitive root modulo `13`, giving a
global `7`-ary affine panmagic coset `linPerm 2 * D_13` whose square `linPerm 4 * D_13` (`k = 2`,
`13 = 2 * (4 - 1) * 2 + 1`) is a strictly `4`-ary affine panmagic coset with strict proper Post
cover. -/
theorem witness_primeStrictArity_thirteen :
    let r : (ZMod 13)ˣ := ZMod.unitOfCoprime 2 (by decide)
    let a : (ZMod 13)ˣ := r ^ 2
    let C_global : Set (Equiv.Perm (ZMod 13)) :=
      (fun δ ↦ linPerm r * δ) '' (dihedralPermSubgroup 13 : Set (Equiv.Perm (ZMod 13)))
    let C_strict : Set (Equiv.Perm (ZMod 13)) :=
      (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup 13 : Set (Equiv.Perm (ZMod 13)))
    IsAffinePanmagicCoset 13 C_global ∧
      C_global.IsStrictlyNary 7 ∧
      IsAffinePanmagicCoset 13 C_strict ∧
      C_strict.IsStrictlyNary 4 ∧
      Set.postCover C_strict ≠ affinePermSubgroup 13 := by
  intro r a C_global C_strict
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hr : Subgroup.zpowers r = ⊤ := zpowers_two_zmod_thirteen_eq_top
  have hglob := isStrictlyNary_leftCoset_primitiveRoot (p := 13) (by decide) hr
  have hpan_g : IsAffinePanmagicCoset 13 C_global := by
    simpa only [pow_one] using isAffinePanmagicCoset_linPerm_pow_primitiveRoot
      (p := 13) (N := 7) (k := 1) (by decide) (by decide) (by decide) hr
  have hpan_s : IsAffinePanmagicCoset 13 C_strict :=
    isAffinePanmagicCoset_linPerm_pow_primitiveRoot (p := 13) (N := 4) (k := 2)
      (by decide) (by decide) (by decide) hr
  have hstr_s : C_strict.IsStrictlyNary 4 :=
    isStrictlyNary_linPerm_pow_primitiveRoot (p := 13) (N := 4) (k := 2)
      (by decide) (by decide) (by decide) hr
  refine ⟨hpan_g, hglob.2.2.1, hpan_s, hstr_s, ?_⟩
  intro heq
  have ha : IsPanmagicUnit a := (isAffinePanmagicCoset_linPerm_iff a).mp hpan_s
  have hcard : Nat.card ((Subgroup.closure (insert (linPerm a)
      (dihedralPermSubgroup 13 : Set (Equiv.Perm (ZMod 13))))) ⧸
      (dihedralPermSubgroup 13).subgroupOf _) = 3 := by
    have hq := (primeStrictArity (p := 13) (by decide) ha).2.2.2.2.2.2.2.2.some
    have hord : orderOf (a ^ 2) = 3 :=
      orderOf_pow_two_mul_of_primitiveRoot (p := 13) (by decide) (N := 4) (k := 2)
        (by decide) (by decide) hr
    rw [Nat.card_congr hq.toEquiv, Nat.card_congr (Multiplicative.toAdd), Nat.card_zmod,
      Nat.add_sub_cancel, hord]
  have hcov : Set.postCover C_strict =
      Subgroup.closure (insert (linPerm a)
        (dihedralPermSubgroup 13 : Set (Equiv.Perm (ZMod 13)))) :=
    (primeStrictArity (p := 13) (by decide) ha).2.2.2.2.2.1
  rw [hcov] at heq
  have hcard6 : Nat.card (affinePermSubgroup 13 ⧸
      (dihedralPermSubgroup 13).subgroupOf (affinePermSubgroup 13)) = 6 := by
    rw [Nat.card_congr (affinePermQuotientMulEquiv (p := 13) (by decide) hr).toEquiv,
      Nat.card_congr (Multiplicative.toAdd), Nat.card_zmod]
  have heq' := QuotientGroup.equivQuotientSubgroupOfOfEq
    (A' := dihedralPermSubgroup 13) (B' := dihedralPermSubgroup 13) rfl heq
  rw [Nat.card_congr heq'.toEquiv, hcard6] at hcard
  omega

end Papers.arxiv_2606_22221
