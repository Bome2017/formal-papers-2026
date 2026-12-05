module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Cao Minh, Nguyen Vu Hoang Minh, Dung
   Nguyen, Tung T. Nguyen, Nguyen Duy Tan, Duong Tran, "Cyclotomic factors of rational necklace
   functions", arXiv:2606.02324 (v1), https://arxiv.org/abs/2606.02324. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Algebra.Exact.Basic
public import Papers.arxiv_2606_02324.Defs

import PaperLib.FieldTheory.RatFunc.FractionDegree
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Ring-Theoretic Properties of the Mahler Algebra $\mathbb{Z}[\mathbb{Z}^\circ]$

This module formalizes Appendix A of `arXiv:2606.02324v1` (`REU2025_arxiv.tex`, lines 1480–1759):

1. **Monoid decomposition and positive-algebra domain property**: the monoid isomorphism
   `nonZeroIntEquivUnitsProdPNat` ($\mathbb{Z}^\circ \simeq^* \mathbb{Z}^\times \times
   \mathbb{N}_+$), unique decomposition of $\alpha \in \mathbb{Z}[\mathbb{Z}^\circ]$ as
   $A + [-1]B$ with $A, B \in \mathbb{Z}[\mathbb{N}^\circ]$ (`posPartMahler`, `negPartMahler`),
   and absence of zero-divisors in $\mathbb{Z}[\mathbb{N}^\circ]$ (`posMahler_mul_eq_zero`).
2. **Classification of zero-divisors (Theorem A.1)**: `invSymmetryPlus * invSymmetryMinus = 0`,
   characterization of the principal ideals $\langle [1] + [-1] \rangle$ and
   $\langle [1] - [-1] \rangle$ by coefficient symmetry $a_p = \pm a_{-p}$, and exact
   classification of zero-divisors in $\mathbb{Z}[\mathbb{Z}^\circ]$
   (`exists_ne_zero_mul_eq_zero_iff`, `nonzero_zero_divisor_iff`).
3. **Exactness of inversion symmetries (Definition A.2 & Proposition A.3)**: exactness of
   $M \xrightarrow{[1]-[-1]} M \xrightarrow{[1]+[-1]} M \xrightarrow{[1]-[-1]} M$ on
   $M = \mathbb{Q}(X)$ (`mahlerAction_invSymmetry_exact`).
4. **Faithfulness of $\mathbb{Z}[\mathbb{N}^\circ]$ on nonconstant functions (Lemma A.4)**:
   `posMahler_eq_zero_of_mahlerAction_eq_zero` via clearing denominators and degree comparison.
5. **Annihilator ideals of nonconstant rational functions (Corollary A.5 & Theorem A.6)**:
   even/odd inversion decomposition (`evenInvPart`, `oddInvPart`), Corollary A.5
   (`mem_span_invSymmetry_of_mahlerAction_eq_zero`), individual cases and exhaustive 4-way
   classification (`mahlerAnnihilator_classification`), and four explicit non-vacuity witnesses.

## Main declarations

- `Papers.«arxiv-2606.02324».nonZeroIntEquivUnitsProdPNat`,
  `Papers.«arxiv-2606.02324».posPartMahler`, `Papers.«arxiv-2606.02324».negPartMahler`,
  `Papers.«arxiv-2606.02324».mahler_eq_posPart_add_negOne_mul_negPart`,
  `Papers.«arxiv-2606.02324».posMahler_mul_eq_zero`
- `Papers.«arxiv-2606.02324».invSymmetryPlus_mul_invSymmetryMinus`,
  `Papers.«arxiv-2606.02324».exists_ne_zero_mul_eq_zero_iff`,
  `Papers.«arxiv-2606.02324».nonzero_zero_divisor_iff`
- `Papers.«arxiv-2606.02324».mahlerAction_invSymmetry_exact`
- `Papers.«arxiv-2606.02324».posMahler_eq_zero_of_mahlerAction_eq_zero`,
  `Papers.«arxiv-2606.02324».mem_span_invSymmetry_of_mahlerAction_eq_zero`
- `Papers.«arxiv-2606.02324».evenInvPart`, `Papers.«arxiv-2606.02324».oddInvPart`,
  `Papers.«arxiv-2606.02324».oddInvPart_eq_C_imp_eq_zero`,
  `Papers.«arxiv-2606.02324».mahlerAnnihilator_of_evenInvPart_eq_zero`,
  `Papers.«arxiv-2606.02324».mahlerAnnihilator_of_evenInvPart_eq_C_ne_zero`,
  `Papers.«arxiv-2606.02324».mahlerAnnihilator_of_oddInvPart_eq_zero`,
  `Papers.«arxiv-2606.02324».mahlerAnnihilator_of_even_and_odd_nonconstant`,
  `Papers.«arxiv-2606.02324».mahlerAnnihilator_classification`

## Source correspondence

- `REU2025_arxiv.tex` (`arXiv:2606.02324v1`):
  - Appendix A (lines 1481–1505): `nonZeroIntEquivUnitsProdPNat`, `posPartMahler`,
    `negPartMahler`, `mahler_eq_posPart_add_negOne_mul_negPart`, `mahler_decomp_unique`,
    `posMahler_mul_eq_zero`, `invSymmetryPlus_mul_invSymmetryMinus`.
  - Theorem A.1 (`\label{thm:zero_divisors}`, lines 1485–1528):
    `mem_span_invSymmetryPlus_iff`, `mem_span_invSymmetryMinus_iff`,
    `mem_span_invSymmetryPlus_iff_coeff`, `mem_span_invSymmetryMinus_iff_coeff`,
    `exists_ne_zero_mul_eq_zero_iff`, `nonzero_zero_divisor_iff`.
  - Definition A.2 & Proposition A.3 (lines 1533–1571):
    `exact_mahlerAction_invSymmetryMinus_invSymmetryPlus`,
    `exact_mahlerAction_invSymmetryPlus_invSymmetryMinus`, `mahlerAction_invSymmetry_exact`.
  - Lemma A.4 (lines 1573–1669): `posMahler_eq_zero_of_mahlerAction_eq_zero`.
  - Corollary A.5 (lines 1671–1716): `mem_span_invSymmetry_of_mahlerAction_eq_zero`.
  - Theorem A.6 (lines 1722–1759): `evenInvPart`, `oddInvPart`, `oddInvPart_eq_C_imp_eq_zero`,
    `mahlerAnnihilator_of_evenInvPart_eq_zero`, `mahlerAnnihilator_of_evenInvPart_eq_C_ne_zero`,
    `mahlerAnnihilator_of_oddInvPart_eq_zero`, `mahlerAnnihilator_of_even_and_odd_nonconstant`,
    `mahlerAnnihilator_classification`, and non-vacuity witnesses
    `mahlerAnnihilator_witness_case1`, `mahlerAnnihilator_witness_case2`,
    `mahlerAnnihilator_witness_case3`, `mahlerAnnihilator_witness_case5`.
-/

public section

namespace Papers.arxiv_2606_02324

open Polynomial
open scoped nonZeroDivisors

/-! ### Decomposition of $\mathbb{Z}^\circ$ and $\mathbb{Z}[\mathbb{Z}^\circ]$ -/

/-- Canonical multiplicative monoid isomorphism
$\mathbb{Z}^\circ \simeq^* \mathbb{Z}^\times \times \mathbb{N}_+$ separating sign and absolute
value. -/
def nonZeroIntEquivUnitsProdPNat : ℤ⁰ ≃* ℤˣ × ℕ+ where
  toFun m :=
    (if 0 < (m : ℤ) then 1 else -1,
      mkPNat (m : ℤ).natAbs (Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp m.2)))
  invFun p :=
    ⟨(p.1 : ℤ) * (p.2 : ℕ),
      mem_nonZeroDivisors_of_ne_zero
        (mul_ne_zero (Units.ne_zero p.1) (Int.natCast_ne_zero.mpr p.2.ne_zero))⟩
  left_inv m := by
    apply Subtype.ext
    dsimp only
    rw [coe_mkPNat]
    by_cases hpos : 0 < (m : ℤ)
    · rw [ite_eq_left hpos, Units.val_one, one_mul, Int.natAbs_of_nonneg hpos.le]
    · rw [ite_eq_right hpos, Units.val_neg, Units.val_one, neg_one_mul,
        Int.ofNat_natAbs_of_nonpos (le_of_not_gt hpos), neg_neg]
  right_inv p := by
    rcases p with ⟨u, n⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · have hpos : (0 : ℤ) < ((1 : ℤˣ) : ℤ) * (n : ℕ) := by
        simp only [Units.val_one, one_mul]; exact_mod_cast n.pos
      refine Prod.ext (Units.ext ?_) (PNat.eq ?_)
      · dsimp only; rw [ite_eq_left hpos]
      · dsimp only; rw [coe_mkPNat]; simp
    · have hneg : ¬ (0 : ℤ) < ((-1 : ℤˣ) : ℤ) * (n : ℕ) := by
        simp only [Units.val_neg, Units.val_one, neg_one_mul, not_lt]
        have : (0 : ℤ) ≤ (n : ℕ) := Nat.cast_nonneg _
        omega
      refine Prod.ext (Units.ext ?_) (PNat.eq ?_)
      · dsimp only; rw [ite_eq_right hneg]
      · dsimp only; rw [coe_mkPNat]; simp
  map_mul' a b := by
    have ha0 : (a : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.2
    have hb0 : (b : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    refine Prod.ext (Units.ext ?_) (PNat.eq ?_)
    · dsimp only [Prod.fst_mul, Submonoid.coe_mul, Units.val_mul]
      rcases lt_or_gt_of_ne ha0 with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
      · rw [ite_eq_left (mul_pos_of_neg_of_neg ha hb), ite_eq_right (not_lt.mpr ha.le),
          ite_eq_right (not_lt.mpr hb.le)]
        simp
      · rw [ite_eq_right (not_lt.mpr (mul_neg_of_neg_of_pos ha hb).le),
          ite_eq_right (not_lt.mpr ha.le), ite_eq_left hb]
        simp
      · rw [ite_eq_right (not_lt.mpr (mul_neg_of_pos_of_neg ha hb).le),
          ite_eq_left ha, ite_eq_right (not_lt.mpr hb.le)]
        simp
      · rw [ite_eq_left (mul_pos ha hb), ite_eq_left ha, ite_eq_left hb]
        simp
    · dsimp only [Prod.snd_mul, PNat.mul_coe, Submonoid.coe_mul]
      rw [coe_mkPNat, coe_mkPNat, coe_mkPNat]
      exact Int.natAbs_mul (a : ℤ) (b : ℤ)

/-- Map sending $p \in \mathbb{N}_+$ to $-p \in \mathbb{Z}^\circ$. -/
def negPnatToNonZeroInt (p : ℕ+) : ℤ⁰ :=
  negOneNonZeroInt * pnatToNonZeroInt p

theorem negPnatToNonZeroInt_def (p : ℕ+) :
    negPnatToNonZeroInt p = negOneNonZeroInt * pnatToNonZeroInt p := by rfl

@[simp, grind =]
theorem coe_negPnatToNonZeroInt (p : ℕ+) : (negPnatToNonZeroInt p : ℤ) = -(p : ℕ) := by
  simp [negPnatToNonZeroInt]

theorem negPnatToNonZeroInt_injective : Function.Injective negPnatToNonZeroInt := by
  intro a b h
  have hmul := congrArg (negOneNonZeroInt * ·) h
  simp only [negPnatToNonZeroInt, ← mul_assoc, negOneNonZeroInt_mul_self, one_mul] at hmul
  exact pnatToNonZeroInt_injective hmul

/-- Positive-index part $A = \sum_{p \in \mathbb{N}_+} a_p [p] \in \mathbb{Z}[\mathbb{N}^\circ]$
of $\alpha \in \mathbb{Z}[\mathbb{Z}^\circ]$. -/
noncomputable def posPartMahler (α : MonoidAlgebra ℤ ℤ⁰) : MonoidAlgebra ℤ ℕ+ :=
  MonoidAlgebra.ofCoeff (α.coeff.comapDomain pnatToNonZeroInt pnatToNonZeroInt_injective.injOn)

theorem posPartMahler_def (α : MonoidAlgebra ℤ ℤ⁰) :
    posPartMahler α = MonoidAlgebra.ofCoeff
      (α.coeff.comapDomain pnatToNonZeroInt pnatToNonZeroInt_injective.injOn) := by rfl

/-- Negative-index part $B = \sum_{p \in \mathbb{N}_+} a_{-p} [p] \in \mathbb{Z}[\mathbb{N}^\circ]$
of $\alpha \in \mathbb{Z}[\mathbb{Z}^\circ]$. -/
noncomputable def negPartMahler (α : MonoidAlgebra ℤ ℤ⁰) : MonoidAlgebra ℤ ℕ+ :=
  MonoidAlgebra.ofCoeff
    (α.coeff.comapDomain negPnatToNonZeroInt negPnatToNonZeroInt_injective.injOn)

theorem negPartMahler_def (α : MonoidAlgebra ℤ ℤ⁰) :
    negPartMahler α = MonoidAlgebra.ofCoeff
      (α.coeff.comapDomain negPnatToNonZeroInt negPnatToNonZeroInt_injective.injOn) := by rfl

@[simp, grind =]
theorem coeff_posPartMahler (α : MonoidAlgebra ℤ ℤ⁰) (p : ℕ+) :
    (posPartMahler α).coeff p = α.coeff (pnatToNonZeroInt p) := by
  rfl

@[simp, grind =]
theorem coeff_negPartMahler (α : MonoidAlgebra ℤ ℤ⁰) (p : ℕ+) :
    (negPartMahler α).coeff p = α.coeff (negPnatToNonZeroInt p) := by
  rfl

@[simp, grind =]
theorem posPartMahler_zero : posPartMahler 0 = 0 := by
  ext p; simp

@[simp, grind =]
theorem negPartMahler_zero : negPartMahler 0 = 0 := by
  ext p; simp

@[simp]
theorem coeff_posToMahler_negPnat (A : MonoidAlgebra ℤ ℕ+) (p : ℕ+) :
    (posToMahler A).coeff (negPnatToNonZeroInt p) = 0 := by
  rw [posToMahler_def]
  change (Finsupp.mapDomain pnatToNonZeroInt A.coeff) (negPnatToNonZeroInt p) = 0
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨q, hq⟩
  have hval := congrArg Subtype.val hq
  simp only [coe_pnatToNonZeroInt, coe_negPnatToNonZeroInt] at hval
  have hqpos : 0 < (q : ℕ) := q.pos
  have hppos : 0 < (p : ℕ) := p.pos
  omega

theorem coeff_single_negOne_mul (β : MonoidAlgebra ℤ ℤ⁰) (m : ℤ⁰) :
    (MonoidAlgebra.single negOneNonZeroInt 1 * β).coeff m = β.coeff (negOneNonZeroInt * m) := by
  classical
  conv_lhs => rw [monoidAlgebra_eq_sum_support β, Finset.mul_sum, coeff_finset_sum]
  by_cases hm : negOneNonZeroInt * m ∈ β.coeff.support
  · rw [Finset.sum_eq_single (negOneNonZeroInt * m)]
    · rw [MonoidAlgebra.single_mul_single, one_mul, ← mul_assoc, negOneNonZeroInt_mul_self,
        one_mul]
      change (Finsupp.single m (β.coeff (negOneNonZeroInt * m))) m = _
      rw [Finsupp.single_eq_same]
    · intro n _ hne
      rw [MonoidAlgebra.single_mul_single, one_mul]
      change (Finsupp.single (negOneNonZeroInt * n) (β.coeff n)) m = 0
      refine Finsupp.single_eq_of_ne fun hEq ↦ hne ?_
      have hmul := congrArg (negOneNonZeroInt * ·) hEq
      simpa [← mul_assoc] using hmul.symm
    · intro hnot; exact (hnot hm).elim
  · rw [Finsupp.notMem_support_iff.mp hm]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [MonoidAlgebra.single_mul_single, one_mul]
    change (Finsupp.single (negOneNonZeroInt * n) (β.coeff n)) m = 0
    refine Finsupp.single_eq_of_ne fun hEq ↦ hm ?_
    have hmul := congrArg (negOneNonZeroInt * ·) hEq
    have hEq' : n = negOneNonZeroInt * m := by simpa [← mul_assoc] using hmul.symm
    exact hEq' ▸ hn

private lemma nonZeroInt_eq_pnat_or_negPnat (m : ℤ⁰) :
    (∃ p : ℕ+, m = pnatToNonZeroInt p) ∨ (∃ p : ℕ+, m = negPnatToNonZeroInt p) := by
  have hm0 : (m : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp m.2
  rcases lt_or_gt_of_ne hm0 with hneg | hpos
  · refine Or.inr ⟨mkPNat (-m : ℤ).toNat (by omega), Subtype.ext ?_⟩
    rw [coe_negPnatToNonZeroInt, coe_mkPNat]
    omega
  · refine Or.inl ⟨mkPNat (m : ℤ).toNat (by omega), Subtype.ext ?_⟩
    rw [coe_pnatToNonZeroInt, coe_mkPNat]
    omega

/-- Every $\alpha \in \mathbb{Z}[\mathbb{Z}^\circ]$ decomposes as
$\alpha = A + [-1]B$ with $A = \mathrm{posPartMahler}(\alpha)$ and
$B = \mathrm{negPartMahler}(\alpha)$. -/
theorem mahler_eq_posPart_add_negOne_mul_negPart (α : MonoidAlgebra ℤ ℤ⁰) :
    α = posToMahler (posPartMahler α) +
      MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler (negPartMahler α) := by
  ext m
  rcases nonZeroInt_eq_pnat_or_negPnat m with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · change α.coeff (pnatToNonZeroInt p) = (posToMahler (posPartMahler α)).coeff (pnatToNonZeroInt p)
      + (MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler (negPartMahler α)).coeff
          (pnatToNonZeroInt p)
    rw [coeff_posToMahler_pnat, coeff_posPartMahler, coeff_single_negOne_mul,
      ← negPnatToNonZeroInt_def, coeff_posToMahler_negPnat, add_zero]
  · change α.coeff (negPnatToNonZeroInt p) =
      (posToMahler (posPartMahler α)).coeff (negPnatToNonZeroInt p) +
      (MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler (negPartMahler α)).coeff
        (negPnatToNonZeroInt p)
    rw [coeff_posToMahler_negPnat, zero_add, coeff_single_negOne_mul, negPnatToNonZeroInt_def,
      ← mul_assoc, negOneNonZeroInt_mul_self, one_mul, coeff_posToMahler_pnat, coeff_negPartMahler,
      negPnatToNonZeroInt_def]

@[simp]
theorem posPartMahler_decomp (A B : MonoidAlgebra ℤ ℕ+) :
    posPartMahler (posToMahler A + MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler B) =
      A := by
  ext p
  rw [coeff_posPartMahler]
  change (posToMahler A).coeff (pnatToNonZeroInt p) +
      (MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler B).coeff (pnatToNonZeroInt p) =
    A.coeff p
  rw [coeff_posToMahler_pnat, coeff_single_negOne_mul, ← negPnatToNonZeroInt_def,
    coeff_posToMahler_negPnat, add_zero]

@[simp]
theorem negPartMahler_decomp (A B : MonoidAlgebra ℤ ℕ+) :
    negPartMahler (posToMahler A + MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler B) =
      B := by
  ext p
  rw [coeff_negPartMahler]
  change (posToMahler A).coeff (negPnatToNonZeroInt p) +
      (MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler B).coeff (negPnatToNonZeroInt p) =
    B.coeff p
  rw [coeff_posToMahler_negPnat, zero_add, coeff_single_negOne_mul, negPnatToNonZeroInt_def,
    ← mul_assoc, negOneNonZeroInt_mul_self, one_mul, coeff_posToMahler_pnat]

/-- Uniqueness of the decomposition $\alpha = A + [-1]B$ in $\mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem mahler_decomp_unique {A₁ B₁ A₂ B₂ : MonoidAlgebra ℤ ℕ+} :
    posToMahler A₁ + MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler B₁ =
      posToMahler A₂ + MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler B₂ ↔
        A₁ = A₂ ∧ B₁ = B₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hB⟩ ↦ by rw [hA, hB]⟩
  · have := congrArg posPartMahler h; simpa using this
  · have := congrArg negPartMahler h; simpa using this

theorem mahler_decomp_eq_zero_iff {A B : MonoidAlgebra ℤ ℕ+} :
    posToMahler A + MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler B = 0 ↔
      A = 0 ∧ B = 0 := by
  have h0 : (0 : MonoidAlgebra ℤ ℤ⁰) =
      posToMahler 0 + MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler 0 := by simp
  conv_lhs => rw [h0]
  exact mahler_decomp_unique

theorem mahler_decomp_mul (A B C D : MonoidAlgebra ℤ ℕ+) :
    (posToMahler A + MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler B) *
        (posToMahler C + MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler D) =
      posToMahler (A * C + B * D) +
        MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler (A * D + B * C) := by
  have hsq : (MonoidAlgebra.single negOneNonZeroInt (1 : ℤ)) *
      MonoidAlgebra.single negOneNonZeroInt 1 = 1 := by
    rw [MonoidAlgebra.single_mul_single, negOneNonZeroInt_mul_self, one_mul, MonoidAlgebra.one_def]
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul]
  linear_combination (posToMahler B * posToMahler D) * hsq

/-- Absence of zero-divisors in the positive Mahler algebra $\mathbb{Z}[\mathbb{N}^\circ]$:
$A \cdot B = 0$ if and only if $A = 0$ or $B = 0$. -/
theorem posMahler_mul_eq_zero (A B : MonoidAlgebra ℤ ℕ+) :
    A * B = 0 ↔ A = 0 ∨ B = 0 := by
  refine ⟨fun hAB ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  by_contra hne
  push Not at hne
  have hA : A.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro h0; exact hne.1 (MonoidAlgebra.coeff_injective (by simpa using h0)))
  have hB : B.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro h0; exact hne.2 (MonoidAlgebra.coeff_injective (by simpa using h0)))
  let a₀ : ℕ+ := A.coeff.support.max' hA
  let b₀ : ℕ+ := B.coeff.support.max' hB
  have ha₀ : a₀ ∈ A.coeff.support := Finset.max'_mem _ hA
  have hb₀ : b₀ ∈ B.coeff.support := Finset.max'_mem _ hB
  have huniq : UniqueMul A.coeff.support B.coeff.support a₀ b₀ := by
    intro a b ha hb heq
    have ha_le : (a : ℕ) ≤ (a₀ : ℕ) := Finset.le_max' A.coeff.support a ha
    have hb_le : (b : ℕ) ≤ (b₀ : ℕ) := Finset.le_max' B.coeff.support b hb
    have hval : (a : ℕ) * (b : ℕ) = (a₀ : ℕ) * (b₀ : ℕ) := congrArg PNat.val heq
    have ha_eq : (a : ℕ) = (a₀ : ℕ) := by
      by_contra hane
      have halt : (a : ℕ) < (a₀ : ℕ) := lt_of_le_of_ne ha_le hane
      have hmul_lt : (a : ℕ) * (b : ℕ) < (a₀ : ℕ) * (b₀ : ℕ) :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right halt b.pos)
          (Nat.mul_le_mul_left (a₀ : ℕ) hb_le)
      omega
    have hb_eq : (b : ℕ) = (b₀ : ℕ) :=
      Nat.eq_of_mul_eq_mul_left a₀.pos (ha_eq ▸ hval)
    exact ⟨PNat.eq ha_eq, PNat.eq hb_eq⟩
  have hcoeff := MonoidAlgebra.coeff_mul_mul_of_uniqueMul huniq
  rw [hAB] at hcoeff
  have hne0 : A.coeff a₀ * B.coeff b₀ ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.mp ha₀) (Finsupp.mem_support_iff.mp hb₀)
  exact hne0 hcoeff.symm

/-! ### Theorem A.1: Classification of Zero-Divisors in $\mathbb{Z}[\mathbb{Z}^\circ]$ -/

/-- Fundamental zero-divisor relation $([1] + [-1])([1] - [-1]) = 0$ in
$\mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem invSymmetryPlus_mul_invSymmetryMinus :
    invSymmetryPlus * invSymmetryMinus = 0 := by
  rw [invSymmetryPlus_def, invSymmetryMinus_def]
  have h1 : (MonoidAlgebra.single (1 : ℤ⁰) (1 : ℤ)) * MonoidAlgebra.single 1 1 =
      MonoidAlgebra.single 1 1 := by
    rw [MonoidAlgebra.single_mul_single, mul_one, mul_one]
  have hneg : MonoidAlgebra.single negOneNonZeroInt (1 : ℤ) *
      MonoidAlgebra.single negOneNonZeroInt 1 = MonoidAlgebra.single 1 1 := by
    rw [MonoidAlgebra.single_mul_single, negOneNonZeroInt_mul_self, mul_one]
  linear_combination h1 - hneg

theorem invSymmetryPlus_ne_zero : invSymmetryPlus ≠ 0 := by
  intro h0
  have hc := congrArg (fun x : MonoidAlgebra ℤ ℤ⁰ ↦ x.coeff 1) h0
  rw [invSymmetryPlus_def] at hc
  have h1ne : negOneNonZeroInt ≠ (1 : ℤ⁰) := by
    intro h; have := congrArg Subtype.val h; norm_num at this
  change (Finsupp.single (1 : ℤ⁰) (1 : ℤ)) 1 + (Finsupp.single negOneNonZeroInt 1) 1 = 0 at hc
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1ne.symm, add_zero] at hc
  exact one_ne_zero hc

theorem invSymmetryMinus_ne_zero : invSymmetryMinus ≠ 0 := by
  intro h0
  have hc := congrArg (fun x : MonoidAlgebra ℤ ℤ⁰ ↦ x.coeff 1) h0
  rw [invSymmetryMinus_def] at hc
  have h1ne : negOneNonZeroInt ≠ (1 : ℤ⁰) := by
    intro h; have := congrArg Subtype.val h; norm_num at this
  change (Finsupp.single (1 : ℤ⁰) (1 : ℤ)) 1 - (Finsupp.single negOneNonZeroInt 1) 1 = 0 at hc
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1ne.symm, sub_zero] at hc
  exact one_ne_zero hc

private lemma invSymmetryPlus_eq_decomp :
    invSymmetryPlus = posToMahler 1 + MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler 1 := by
  rw [invSymmetryPlus_def, map_one, mul_one, MonoidAlgebra.one_def]

private lemma invSymmetryMinus_eq_decomp :
    invSymmetryMinus =
      posToMahler 1 + MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler (-1) := by
  rw [invSymmetryMinus_def, map_one, map_neg, map_one, mul_neg, mul_one, MonoidAlgebra.one_def,
    sub_eq_add_neg]

/-- Membership in $\langle [1] + [-1] \rangle$ is equivalent to equality of positive and negative
parts ($A = B$). -/
theorem mem_span_invSymmetryPlus_iff (α : MonoidAlgebra ℤ ℤ⁰) :
    α ∈ Ideal.span {invSymmetryPlus} ↔ posPartMahler α = negPartMahler α := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨β, rfl⟩
    rw [mahler_eq_posPart_add_negOne_mul_negPart β, invSymmetryPlus_eq_decomp, mahler_decomp_mul,
      one_mul, one_mul, posPartMahler_decomp, negPartMahler_decomp, add_comm]
  · intro hAB
    refine ⟨posToMahler (posPartMahler α), ?_⟩
    conv_lhs => rw [mahler_eq_posPart_add_negOne_mul_negPart α, ← hAB]
    rw [invSymmetryPlus_def, add_mul, ← MonoidAlgebra.one_def, one_mul]

/-- Membership in $\langle [1] - [-1] \rangle$ is equivalent to opposite positive and negative
parts ($A = -B$). -/
theorem mem_span_invSymmetryMinus_iff (α : MonoidAlgebra ℤ ℤ⁰) :
    α ∈ Ideal.span {invSymmetryMinus} ↔ posPartMahler α = -negPartMahler α := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨β, rfl⟩
    rw [mahler_eq_posPart_add_negOne_mul_negPart β, invSymmetryMinus_eq_decomp, mahler_decomp_mul,
      one_mul, neg_one_mul, posPartMahler_decomp, negPartMahler_decomp]
    ring
  · intro hAB
    refine ⟨posToMahler (posPartMahler α), ?_⟩
    have hB : negPartMahler α = -posPartMahler α := by rw [hAB, neg_neg]
    conv_lhs => rw [mahler_eq_posPart_add_negOne_mul_negPart α, hB]
    rw [invSymmetryMinus_def, sub_mul, ← MonoidAlgebra.one_def, one_mul, map_neg, mul_neg,
      sub_eq_add_neg]

/-- Coefficient-symmetry characterization of $\langle [1] + [-1] \rangle$ ("even" elements:
$a_p = a_{-p}$ for all $p \in \mathbb{N}_+$). -/
theorem mem_span_invSymmetryPlus_iff_coeff (α : MonoidAlgebra ℤ ℤ⁰) :
    α ∈ Ideal.span {invSymmetryPlus} ↔
      ∀ p : ℕ+, α.coeff (pnatToNonZeroInt p) = α.coeff (negOneNonZeroInt * pnatToNonZeroInt p) := by
  rw [mem_span_invSymmetryPlus_iff]
  constructor
  · intro h p
    have hp := congrArg (fun x : MonoidAlgebra ℤ ℕ+ ↦ x.coeff p) h
    simpa [negPnatToNonZeroInt_def] using hp
  · intro h
    ext p
    simpa [negPnatToNonZeroInt_def] using h p

/-- Coefficient-symmetry characterization of $\langle [1] - [-1] \rangle$ ("odd" elements:
$a_p = -a_{-p}$ for all $p \in \mathbb{N}_+$). -/
theorem mem_span_invSymmetryMinus_iff_coeff (α : MonoidAlgebra ℤ ℤ⁰) :
    α ∈ Ideal.span {invSymmetryMinus} ↔
      ∀ p : ℕ+,
        α.coeff (pnatToNonZeroInt p) = -α.coeff (negOneNonZeroInt * pnatToNonZeroInt p) := by
  rw [mem_span_invSymmetryMinus_iff]
  constructor
  · intro h p
    have hp := congrArg (fun x : MonoidAlgebra ℤ ℕ+ ↦ x.coeff p) h
    simpa [negPnatToNonZeroInt_def] using hp
  · intro h
    ext p
    simpa [negPnatToNonZeroInt_def] using h p

/-- An element $\alpha \in \mathbb{Z}[\mathbb{Z}^\circ]$ is annihilated by some nonzero
$\beta \in \mathbb{Z}[\mathbb{Z}^\circ]$ if and only if
$\alpha \in \langle [1] + [-1] \rangle \cup \langle [1] - [-1] \rangle$. -/
theorem exists_ne_zero_mul_eq_zero_iff (α : MonoidAlgebra ℤ ℤ⁰) :
    (∃ β : MonoidAlgebra ℤ ℤ⁰, β ≠ 0 ∧ α * β = 0) ↔
      α ∈ Ideal.span {invSymmetryPlus} ∨ α ∈ Ideal.span {invSymmetryMinus} := by
  constructor
  · rintro ⟨β, hβ, hαβ⟩
    set A := posPartMahler α
    set B := negPartMahler α
    set C := posPartMahler β
    set D := negPartMahler β
    have hmul : posToMahler (A * C + B * D) +
        MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler (A * D + B * C) = 0 := by
      rw [← mahler_decomp_mul, ← mahler_eq_posPart_add_negOne_mul_negPart α,
        ← mahler_eq_posPart_add_negOne_mul_negPart β, hαβ]
    obtain ⟨h1, h2⟩ := mahler_decomp_eq_zero_iff.mp hmul
    have hdetC : (A - B) * (A + B) * C = 0 := by linear_combination A * h1 - B * h2
    have hdetD : (A - B) * (A + B) * D = 0 := by linear_combination A * h2 - B * h1
    have hCD : C ≠ 0 ∨ D ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hβ
      rw [mahler_eq_posPart_add_negOne_mul_negPart β]
      change posToMahler C + MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler D = 0
      rw [h0.1, h0.2]
      simp
    have hdet : (A - B) * (A + B) = 0 := by
      rcases hCD with hC | hD
      · exact ((posMahler_mul_eq_zero _ _).mp hdetC).resolve_right hC
      · exact ((posMahler_mul_eq_zero _ _).mp hdetD).resolve_right hD
    rcases (posMahler_mul_eq_zero _ _).mp hdet with hsub | hadd
    · left
      rw [mem_span_invSymmetryPlus_iff]
      exact sub_eq_zero.mp hsub
    · right
      rw [mem_span_invSymmetryMinus_iff]
      exact eq_neg_of_add_eq_zero_left hadd
  · rintro (hplus | hminus)
    · rw [Ideal.mem_span_singleton] at hplus
      rcases hplus with ⟨γ, rfl⟩
      refine ⟨invSymmetryMinus, invSymmetryMinus_ne_zero, ?_⟩
      calc invSymmetryPlus * γ * invSymmetryMinus
          = γ * (invSymmetryPlus * invSymmetryMinus) := by ring
        _ = 0 := by rw [invSymmetryPlus_mul_invSymmetryMinus, mul_zero]
    · rw [Ideal.mem_span_singleton] at hminus
      rcases hminus with ⟨γ, rfl⟩
      refine ⟨invSymmetryPlus, invSymmetryPlus_ne_zero, ?_⟩
      calc invSymmetryMinus * γ * invSymmetryPlus
          = γ * (invSymmetryPlus * invSymmetryMinus) := by ring
        _ = 0 := by rw [invSymmetryPlus_mul_invSymmetryMinus, mul_zero]

/-- Exact characterization of nonzero zero-divisors in $\mathbb{Z}[\mathbb{Z}^\circ]$ as nonzero
even ($a_p = a_{-p}$) or odd ($a_p = -a_{-p}$) elements. -/
theorem nonzero_zero_divisor_iff (α : MonoidAlgebra ℤ ℤ⁰) :
    (α ≠ 0 ∧ ∃ β : MonoidAlgebra ℤ ℤ⁰, β ≠ 0 ∧ α * β = 0) ↔
      α ≠ 0 ∧
        ((∀ p : ℕ+, α.coeff (pnatToNonZeroInt p) = α.coeff (negOneNonZeroInt * pnatToNonZeroInt p))
          ∨ (∀ p : ℕ+, α.coeff (pnatToNonZeroInt p) =
            -α.coeff (negOneNonZeroInt * pnatToNonZeroInt p))) := by
  rw [exists_ne_zero_mul_eq_zero_iff, mem_span_invSymmetryPlus_iff_coeff,
    mem_span_invSymmetryMinus_iff_coeff]

/-! ### Definition A.2 & Proposition A.3: Exactness of Inversion Symmetries -/

private lemma ratFunc_C_half_add_half :
    RatFunc.C (1 / 2 : ℚ) + RatFunc.C (1 / 2 : ℚ) = 1 := by
  rw [← map_add]
  norm_num

/-- Exactness of $\mathbb{Q}(X) \xrightarrow{[1]-[-1]} \mathbb{Q}(X) \xrightarrow{[1]+[-1]}
\mathbb{Q}(X)$, i.e., $\mathrm{Im}([1] - [-1]) = \ker([1] + [-1])$. -/
theorem exact_mahlerAction_invSymmetryMinus_invSymmetryPlus :
    Function.Exact (mahlerAction invSymmetryMinus) (mahlerAction invSymmetryPlus) := by
  intro g
  constructor
  · intro hg
    refine ⟨(1 / 2 : ℚ) • g, ?_⟩
    rw [mahlerAction_invSymmetryPlus] at hg
    have hinv : substZPow negOneNonZeroInt g = -g := eq_neg_of_add_eq_zero_right hg
    rw [RatFunc.smul_eq_C_mul, mahlerAction_invSymmetryMinus, map_mul, substZPow_C, hinv]
    linear_combination g * ratFunc_C_half_add_half
  · rintro ⟨h, rfl⟩
    have hcomp : mahlerAction invSymmetryPlus (mahlerAction invSymmetryMinus h) =
        mahlerAction (invSymmetryPlus * invSymmetryMinus) h := by
      rw [map_mul, mul_apply_eq_comp]
    rw [hcomp, invSymmetryPlus_mul_invSymmetryMinus, map_zero, LinearMap.zero_apply]

/-- Exactness of $\mathbb{Q}(X) \xrightarrow{[1]+[-1]} \mathbb{Q}(X) \xrightarrow{[1]-[-1]}
\mathbb{Q}(X)$, i.e., $\mathrm{Im}([1] + [-1]) = \ker([1] - [-1])$. -/
theorem exact_mahlerAction_invSymmetryPlus_invSymmetryMinus :
    Function.Exact (mahlerAction invSymmetryPlus) (mahlerAction invSymmetryMinus) := by
  intro g
  constructor
  · intro hg
    refine ⟨(1 / 2 : ℚ) • g, ?_⟩
    rw [mahlerAction_invSymmetryMinus] at hg
    have hinv : substZPow negOneNonZeroInt g = g := (sub_eq_zero.mp hg).symm
    rw [RatFunc.smul_eq_C_mul, mahlerAction_invSymmetryPlus, map_mul, substZPow_C, hinv]
    linear_combination g * ratFunc_C_half_add_half
  · rintro ⟨h, rfl⟩
    have hcomp : mahlerAction invSymmetryMinus (mahlerAction invSymmetryPlus h) =
        mahlerAction (invSymmetryMinus * invSymmetryPlus) h := by
      rw [map_mul, mul_apply_eq_comp]
    rw [hcomp, mul_comm, invSymmetryPlus_mul_invSymmetryMinus, map_zero, LinearMap.zero_apply]

/-- The sequence
$M \xrightarrow{[1]-[-1]} M \xrightarrow{[1]+[-1]} M \xrightarrow{[1]-[-1]} M$ is exact on
$M = \mathbb{Q}(X)$. -/
theorem mahlerAction_invSymmetry_exact :
    Function.Exact (mahlerAction invSymmetryMinus) (mahlerAction invSymmetryPlus) ∧
      Function.Exact (mahlerAction invSymmetryPlus) (mahlerAction invSymmetryMinus) :=
  ⟨exact_mahlerAction_invSymmetryMinus_invSymmetryPlus,
   exact_mahlerAction_invSymmetryPlus_invSymmetryMinus⟩

/-! ### Lemma A.4: Faithfulness of $\mathbb{Z}[\mathbb{N}^\circ]$ on Nonconstant Functions -/

private lemma end_finset_sum_apply_ring {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (s : Finset ι) (L : ι → Module.End R M) (x : M) :
    (∑ i ∈ s, L i) x = ∑ i ∈ s, L i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma aeval_X_pow_eq_algebraMap_comp (r : ℚ[X]) (k : ℕ) :
    Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ k) r =
      algebraMap ℚ[X] (RatFunc ℚ) (r.comp (X ^ k)) := by
  induction r using Polynomial.induction_on' with
  | add g h hg hh => simp [hg, hh, Polynomial.add_comp]
  | monomial j c => simp [Polynomial.monomial_comp, ← pow_mul, mul_comm k j]

private lemma substZPow_pnat_div (m : ℕ+) (P Q : ℚ[X]) :
    substZPow (pnatToNonZeroInt m)
        (algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q) =
      algebraMap ℚ[X] (RatFunc ℚ) (P.comp (X ^ (m : ℕ))) /
        algebraMap ℚ[X] (RatFunc ℚ) (Q.comp (X ^ (m : ℕ))) := by
  rw [substZPow_apply_div, coe_pnatToNonZeroInt, zpow_natCast, aeval_X_pow_eq_algebraMap_comp,
    aeval_X_pow_eq_algebraMap_comp]

private lemma comp_X_pow_ne_zero {r : ℚ[X]} (hr : r ≠ 0) (m : ℕ+) :
    r.comp (X ^ (m : ℕ)) ≠ 0 := by
  intro h0
  rcases Polynomial.comp_eq_zero_iff.mp h0 with rfl | ⟨_, hXk⟩
  · exact hr rfl
  · have hdeg := congrArg Polynomial.natDegree hXk
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hdeg
    exact m.ne_zero hdeg

private lemma natDegree_comp_X_pow (r : ℚ[X]) (m : ℕ+) :
    (r.comp (X ^ (m : ℕ))).natDegree = (m : ℕ) * r.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, mul_comm]

private lemma natDegree_sum_lt_of_forall_lt {ι : Type*} (t : Finset ι) (g : ι → ℚ[X])
    {d : ℕ} (hd : 0 < d) (hg : ∀ i ∈ t, (g i).natDegree < d) :
    (∑ i ∈ t, g i).natDegree < d := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hd
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (hg i (Finset.mem_insert_self i t))
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))

private lemma sum_ne_zero_of_unique_max_natDegree {ι : Type*} (s : Finset ι)
    (g : ι → ℚ[X]) {m₀ : ι} (hm₀ : m₀ ∈ s) (hg₀ : g m₀ ≠ 0)
    (hlt : ∀ m ∈ s, m ≠ m₀ → (g m).natDegree < (g m₀).natDegree) :
    ∑ m ∈ s, g m ≠ 0 := by
  classical
  rw [← Finset.add_sum_erase s g hm₀]
  rcases (s.erase m₀).eq_empty_or_nonempty with hemp | ⟨m₁, hm₁⟩
  · rw [hemp, Finset.sum_empty, add_zero]; exact hg₀
  · have hm₁_mem : m₁ ∈ s := Finset.mem_of_mem_erase hm₁
    have hm₁_ne : m₁ ≠ m₀ := Finset.ne_of_mem_erase hm₁
    have hd_pos : 0 < (g m₀).natDegree :=
      lt_of_le_of_lt (Nat.zero_le _) (hlt m₁ hm₁_mem hm₁_ne)
    have hsum_lt : (∑ m ∈ s.erase m₀, g m).natDegree < (g m₀).natDegree :=
      natDegree_sum_lt_of_forall_lt (s.erase m₀) g hd_pos fun m hm ↦
        hlt m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)
    intro h0
    have heq : g m₀ = -(∑ m ∈ s.erase m₀, g m) := eq_neg_of_add_eq_zero_left h0
    have hdeg := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_neg] at hdeg
    omega

private lemma clear_denom_posMahler_eq_C (α : MonoidAlgebra ℤ ℕ+) {P Q : ℚ[X]} (hQ : Q ≠ 0)
    {C : ℚ}
    (hEq : mahlerAction (posToMahler α)
      (algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q) = RatFunc.C C) :
    ∑ m ∈ α.coeff.support,
        (α.coeff m : ℚ) •
          (P.comp (X ^ (m : ℕ)) * ∏ n ∈ α.coeff.support.erase m, Q.comp (X ^ (n : ℕ)))
      = Polynomial.C C * ∏ m ∈ α.coeff.support, Q.comp (X ^ (m : ℕ)) := by
  classical
  have hmul := congrArg (· * algebraMap ℚ[X] (RatFunc ℚ)
      (∏ m ∈ α.coeff.support, Q.comp (X ^ (m : ℕ)))) hEq
  have hlhs :
      mahlerAction (posToMahler α)
          (algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q) *
        algebraMap ℚ[X] (RatFunc ℚ) (∏ m ∈ α.coeff.support, Q.comp (X ^ (m : ℕ))) =
      algebraMap ℚ[X] (RatFunc ℚ)
        (∑ m ∈ α.coeff.support,
          (α.coeff m : ℚ) •
            (P.comp (X ^ (m : ℕ)) * ∏ n ∈ α.coeff.support.erase m, Q.comp (X ^ (n : ℕ)))) := by
    conv_lhs => arg 1; rw [monoidAlgebra_eq_sum_support α]
    rw [map_sum, map_sum, end_finset_sum_apply_ring, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hQm : algebraMap ℚ[X] (RatFunc ℚ) (Q.comp (X ^ (m : ℕ))) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (comp_X_pow_ne_zero hQ m)
    rw [posToMahler_single, mahlerAction_single, substZPow_pnat_div, smul_mul_assoc,
      ← Finset.mul_prod_erase α.coeff.support (fun n ↦ Q.comp (X ^ (n : ℕ))) hm, map_mul,
      ← mul_assoc, div_mul_cancel₀ _ hQm, ← map_mul, Int.cast_smul_eq_zsmul ℚ, map_zsmul]
  rw [hlhs, ← RatFunc.algebraMap_C, ← map_mul] at hmul
  exact RatFunc.algebraMap_injective ℚ hmul

private lemma posMahler_eq_zero_of_clear_denom_natDegree_ne {α : MonoidAlgebra ℤ ℕ+}
    {P Q : ℚ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) (hdeg : P.natDegree ≠ Q.natDegree)
    (hsum : ∑ m ∈ α.coeff.support,
        (α.coeff m : ℚ) •
          (P.comp (X ^ (m : ℕ)) * ∏ n ∈ α.coeff.support.erase m, Q.comp (X ^ (n : ℕ))) = 0) :
    α = 0 := by
  classical
  by_contra hα0
  have hS : α.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    hα0 (MonoidAlgebra.coeff_injective (by simpa using h0))
  let T : ℕ+ → ℚ[X] := fun m ↦
    (α.coeff m : ℚ) • (P.comp (X ^ (m : ℕ)) * ∏ n ∈ α.coeff.support.erase m, Q.comp (X ^ (n : ℕ)))
  have hT_ne : ∀ m ∈ α.coeff.support, T m ≠ 0 := by
    intro m hm
    have hc : (α.coeff m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
    have hprod_ne : (∏ n ∈ α.coeff.support.erase m, Q.comp (X ^ (n : ℕ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun n _ ↦ comp_X_pow_ne_zero hQ n
    dsimp [T]
    rw [Polynomial.smul_eq_C_mul]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (mul_ne_zero (comp_X_pow_ne_zero hP m) hprod_ne)
  have hT_deg : ∀ m ∈ α.coeff.support,
      (T m).natDegree + (m : ℕ) * Q.natDegree =
        (m : ℕ) * P.natDegree + ∑ n ∈ α.coeff.support, (n : ℕ) * Q.natDegree := by
    intro m hm
    have hc : (α.coeff m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
    have hprod_ne : (∏ n ∈ α.coeff.support.erase m, Q.comp (X ^ (n : ℕ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun n _ ↦ comp_X_pow_ne_zero hQ n
    have hdeg_prod : (∏ n ∈ α.coeff.support.erase m, Q.comp (X ^ (n : ℕ))).natDegree =
        ∑ n ∈ α.coeff.support.erase m, (n : ℕ) * Q.natDegree := by
      rw [Polynomial.natDegree_prod _ _ fun n _ ↦ comp_X_pow_ne_zero hQ n]
      exact Finset.sum_congr rfl fun n _ ↦ natDegree_comp_X_pow Q n
    have hdeg_T : (T m).natDegree =
        (m : ℕ) * P.natDegree + ∑ n ∈ α.coeff.support.erase m, (n : ℕ) * Q.natDegree := by
      dsimp [T]
      rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hc,
        Polynomial.natDegree_mul (comp_X_pow_ne_zero hP m) hprod_ne, natDegree_comp_X_pow,
        hdeg_prod]
    rw [hdeg_T, add_assoc, Finset.sum_erase_add α.coeff.support (fun n ↦ (n : ℕ) * Q.natDegree) hm]
  rcases lt_or_gt_of_ne hdeg with hlt | hgt
  · let m₀ : ℕ+ := α.coeff.support.min' hS
    have hm₀ : m₀ ∈ α.coeff.support := Finset.min'_mem _ hS
    have hstrict : ∀ m ∈ α.coeff.support, m ≠ m₀ → (T m).natDegree < (T m₀).natDegree := by
      intro m hm hne
      have hle : (m₀ : ℕ) ≤ (m : ℕ) := Finset.min'_le _ m hm
      have hmlt : (m₀ : ℕ) < (m : ℕ) := lt_of_le_of_ne hle fun heq ↦ hne (PNat.eq heq.symm)
      have h1 := hT_deg m hm
      have h2 := hT_deg m₀ hm₀
      nlinarith
    exact sum_ne_zero_of_unique_max_natDegree α.coeff.support T hm₀ (hT_ne m₀ hm₀) hstrict hsum
  · let m₀ : ℕ+ := α.coeff.support.max' hS
    have hm₀ : m₀ ∈ α.coeff.support := Finset.max'_mem _ hS
    have hstrict : ∀ m ∈ α.coeff.support, m ≠ m₀ → (T m).natDegree < (T m₀).natDegree := by
      intro m hm hne
      have hle : (m : ℕ) ≤ (m₀ : ℕ) := Finset.le_max' _ m hm
      have hmlt : (m : ℕ) < (m₀ : ℕ) := lt_of_le_of_ne hle fun heq ↦ hne (PNat.eq heq)
      have h1 := hT_deg m hm
      have h2 := hT_deg m₀ hm₀
      nlinarith
    exact sum_ne_zero_of_unique_max_natDegree α.coeff.support T hm₀ (hT_ne m₀ hm₀) hstrict hsum

/-- If $\alpha \in \mathbb{Z}[\mathbb{N}^\circ]$ annihilates a nonconstant rational function
$f \in \mathbb{Q}(X) \setminus \mathbb{Q}$, then $\alpha = 0$. -/
theorem posMahler_eq_zero_of_mahlerAction_eq_zero {α : MonoidAlgebra ℤ ℕ+} {f : RatFunc ℚ}
    (hf : ¬ ∃ c : ℚ, f = RatFunc.C c) (hαf : mahlerAction (posToMahler α) f = 0) :
    α = 0 := by
  classical
  have hQ : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hP : f.num ≠ 0 := by
    intro h0
    apply hf
    refine ⟨0, ?_⟩
    rw [← RatFunc.num_div_denom f, h0, map_zero, zero_div, map_zero]
  by_cases hdeg : f.num.natDegree ≠ f.denom.natDegree
  · have hEq : mahlerAction (posToMahler α)
        (algebraMap ℚ[X] (RatFunc ℚ) f.num / algebraMap ℚ[X] (RatFunc ℚ) f.denom) =
        RatFunc.C 0 := by
      rw [RatFunc.num_div_denom, hαf, map_zero]
    have hclear := clear_denom_posMahler_eq_C α hQ hEq
    rw [map_zero, zero_mul] at hclear
    exact posMahler_eq_zero_of_clear_denom_natDegree_ne hP hQ hdeg hclear
  · push Not at hdeg
    have hQpos : 0 < f.denom.natDegree := by
      by_contra h0
      have hQd0 : f.denom.natDegree = 0 := by omega
      have hPd0 : f.num.natDegree = 0 := by omega
      exact hf ((RatFunc.eq_C_iff f).mpr ⟨hPd0, hQd0⟩)
    let c : ℚ := f.num.leadingCoeff / f.denom.leadingCoeff
    let R : ℚ[X] := f.num - Polynomial.C c * f.denom
    have hfg : f = RatFunc.C c +
        algebraMap ℚ[X] (RatFunc ℚ) R / algebraMap ℚ[X] (RatFunc ℚ) f.denom := by
      have hden0 : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 := RatFunc.algebraMap_ne_zero hQ
      conv_lhs => rw [← RatFunc.num_div_denom f]
      dsimp [R]
      rw [map_sub, map_mul, RatFunc.algebraMap_C, sub_div, mul_div_cancel_right₀ _ hden0]
      ring
    have hRne : R ≠ 0 := by
      intro hR0
      apply hf
      refine ⟨c, ?_⟩
      rw [hfg, hR0, map_zero, zero_div, add_zero]
    have hRlt : R.natDegree < f.denom.natDegree := by
      have hc0 : c ≠ 0 := div_ne_zero
        (Polynomial.leadingCoeff_ne_zero.mpr hP) (Polynomial.leadingCoeff_ne_zero.mpr hQ)
      have hle : R.natDegree ≤ f.denom.natDegree := by
        dsimp [R]
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        rw [hdeg, Polynomial.natDegree_C_mul hc0, max_self]
      refine lt_of_le_of_ne hle fun hReq ↦ ?_
      have hcoeff_ne : R.coeff f.denom.natDegree ≠ 0 := by
        rw [← hReq]
        exact Polynomial.leadingCoeff_ne_zero.mpr hRne
      apply hcoeff_ne
      dsimp [R, c]
      rw [Polynomial.coeff_C_mul, ← hdeg, Polynomial.coeff_natDegree, hdeg,
        Polynomial.coeff_natDegree, div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hQ),
        sub_self]
    let C : ℚ := -((posAugmentation α : ℚ) * c)
    have hαg : mahlerAction (posToMahler α)
        (algebraMap ℚ[X] (RatFunc ℚ) R / algebraMap ℚ[X] (RatFunc ℚ) f.denom) = RatFunc.C C := by
      have h0 := hαf
      rw [hfg, map_add, mahlerAction_posToMahler_C] at h0
      have heq := eq_neg_of_add_eq_zero_right h0
      rw [heq]
      dsimp [C]
      rw [map_neg, map_mul, zsmul_eq_mul]
      simp
    have hclear := clear_denom_posMahler_eq_C α hQ hαg
    rcases α.coeff.support.eq_empty_or_nonempty with hemp | hS
    · exact MonoidAlgebra.coeff_injective (by simpa using Finsupp.support_eq_empty.mp hemp)
    · have hC0 : C = 0 := by
        by_contra hCne
        have hD_rhs :
            (Polynomial.C C * ∏ m ∈ α.coeff.support, f.denom.comp (X ^ (m : ℕ))).natDegree =
            ∑ m ∈ α.coeff.support, (m : ℕ) * f.denom.natDegree := by
          rw [Polynomial.natDegree_C_mul hCne,
            Polynomial.natDegree_prod _ _ fun m _ ↦ comp_X_pow_ne_zero hQ m]
          exact Finset.sum_congr rfl fun m _ ↦ natDegree_comp_X_pow f.denom m
        obtain ⟨m₁, hm₁⟩ := hS
        have hD_pos : 0 < ∑ m ∈ α.coeff.support, (m : ℕ) * f.denom.natDegree := by
          have h1 : 0 < (m₁ : ℕ) * f.denom.natDegree := Nat.mul_pos m₁.pos hQpos
          exact lt_of_lt_of_le h1
            (Finset.single_le_sum (f := fun m : ℕ+ ↦ (m : ℕ) * f.denom.natDegree)
              (fun _ _ ↦ Nat.zero_le _) hm₁)
        have hlhs_lt : (∑ m ∈ α.coeff.support,
            (α.coeff m : ℚ) •
              (R.comp (X ^ (m : ℕ)) *
                ∏ n ∈ α.coeff.support.erase m, f.denom.comp (X ^ (n : ℕ)))).natDegree <
            ∑ m ∈ α.coeff.support, (m : ℕ) * f.denom.natDegree := by
          refine natDegree_sum_lt_of_forall_lt α.coeff.support _ hD_pos fun m hm ↦ ?_
          have hcm : (α.coeff m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
          have hprod_e : (∏ n ∈ α.coeff.support.erase m, f.denom.comp (X ^ (n : ℕ))) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun n _ ↦ comp_X_pow_ne_zero hQ n
          rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hcm,
            Polynomial.natDegree_mul (comp_X_pow_ne_zero hRne m) hprod_e, natDegree_comp_X_pow,
            Polynomial.natDegree_prod _ _ fun n _ ↦ comp_X_pow_ne_zero hQ n]
          have hcongr : (∑ n ∈ α.coeff.support.erase m, (f.denom.comp (X ^ (n : ℕ))).natDegree) =
              ∑ n ∈ α.coeff.support.erase m, (n : ℕ) * f.denom.natDegree :=
            Finset.sum_congr rfl fun n _ ↦ natDegree_comp_X_pow f.denom n
          rw [hcongr, ← Finset.sum_erase_add α.coeff.support
            (fun n : ℕ+ ↦ (n : ℕ) * f.denom.natDegree) hm]
          have hmul_lt : (m : ℕ) * R.natDegree < (m : ℕ) * f.denom.natDegree :=
            Nat.mul_lt_mul_of_pos_left hRlt m.pos
          omega
        rw [hclear, hD_rhs] at hlhs_lt
        exact lt_irrefl _ hlhs_lt
      rw [hC0, map_zero, zero_mul] at hclear
      exact posMahler_eq_zero_of_clear_denom_natDegree_ne hRne hQ hRlt.ne hclear

/-! ### Even/Odd Inversion Decomposition, Corollary A.5, and Theorem A.6 -/

/-- Even inversion part $f_+(x) = \frac{f(x) + f(1/x)}{2}$ of $f \in \mathbb{Q}(X)$. -/
noncomputable def evenInvPart (f : RatFunc ℚ) : RatFunc ℚ :=
  (1 / 2 : ℚ) • (f + substZPow negOneNonZeroInt f)

theorem evenInvPart_def (f : RatFunc ℚ) :
    evenInvPart f = (1 / 2 : ℚ) • (f + substZPow negOneNonZeroInt f) := by rfl

/-- Odd inversion part $f_-(x) = \frac{f(x) - f(1/x)}{2}$ of $f \in \mathbb{Q}(X)$. -/
noncomputable def oddInvPart (f : RatFunc ℚ) : RatFunc ℚ :=
  (1 / 2 : ℚ) • (f - substZPow negOneNonZeroInt f)

theorem oddInvPart_def (f : RatFunc ℚ) :
    oddInvPart f = (1 / 2 : ℚ) • (f - substZPow negOneNonZeroInt f) := by rfl

theorem evenInvPart_add_oddInvPart (f : RatFunc ℚ) :
    evenInvPart f + oddInvPart f = f := by
  rw [evenInvPart_def, oddInvPart_def, RatFunc.smul_eq_C_mul, RatFunc.smul_eq_C_mul]
  linear_combination f * ratFunc_C_half_add_half

@[simp]
theorem substZPow_negOne_evenInvPart (f : RatFunc ℚ) :
    substZPow negOneNonZeroInt (evenInvPart f) = evenInvPart f := by
  rw [evenInvPart_def, RatFunc.smul_eq_C_mul, map_mul, substZPow_C, map_add,
    substZPow_substZPow, negOneNonZeroInt_mul_self, substZPow_one, AlgHom.id_apply, add_comm]

@[simp]
theorem substZPow_negOne_oddInvPart (f : RatFunc ℚ) :
    substZPow negOneNonZeroInt (oddInvPart f) = -oddInvPart f := by
  rw [oddInvPart_def, RatFunc.smul_eq_C_mul, map_mul, substZPow_C, map_sub,
    substZPow_substZPow, negOneNonZeroInt_mul_self, substZPow_one, AlgHom.id_apply]
  ring

/-- If the odd inversion part $f_-$ of $f \in \mathbb{Q}(X)$ equals a constant $c \in \mathbb{Q}$,
then $c = 0$. -/
theorem oddInvPart_eq_C_imp_eq_zero {f : RatFunc ℚ} {c : ℚ} (h : oddInvPart f = RatFunc.C c) :
    c = 0 := by
  have hinv := congrArg (substZPow negOneNonZeroInt) h
  rw [substZPow_negOne_oddInvPart, substZPow_C, h] at hinv
  have h2 : RatFunc.C (c + c) = 0 := by
    rw [map_add]
    exact add_eq_zero_iff_eq_neg.mpr hinv.symm
  have hcc : c + c = 0 := by
    have hinj : Function.Injective (RatFunc.C : ℚ →+* RatFunc ℚ) := RingHom.injective _
    exact hinj (by simpa using h2)
  linarith

private lemma substZPow_negOne_mahlerAction (α : MonoidAlgebra ℤ ℤ⁰) (f : RatFunc ℚ) :
    substZPow negOneNonZeroInt (mahlerAction α f) =
      mahlerAction α (substZPow negOneNonZeroInt f) := by
  have h1 : substZPow negOneNonZeroInt (mahlerAction α f) =
      mahlerAction (MonoidAlgebra.single negOneNonZeroInt 1 * α) f := by
    rw [map_mul, mul_apply_eq_comp, mahlerAction_single, one_zsmul]
  have h2 : mahlerAction α (substZPow negOneNonZeroInt f) =
      mahlerAction (α * MonoidAlgebra.single negOneNonZeroInt 1) f := by
    rw [map_mul, mul_apply_eq_comp, mahlerAction_single, one_zsmul]
  rw [h1, h2, mul_comm]

theorem mahlerAction_eq_add_even_odd (α : MonoidAlgebra ℤ ℤ⁰) (f : RatFunc ℚ) :
    mahlerAction α f =
      mahlerAction (posToMahler (posPartMahler α + negPartMahler α)) (evenInvPart f) +
        mahlerAction (posToMahler (posPartMahler α - negPartMahler α)) (oddInvPart f) := by
  conv_lhs => rw [← evenInvPart_add_oddInvPart f, map_add,
    mahler_eq_posPart_add_negOne_mul_negPart α]
  have heven : mahlerAction (posToMahler (posPartMahler α) +
        MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler (negPartMahler α)) (evenInvPart f) =
      mahlerAction (posToMahler (posPartMahler α + negPartMahler α)) (evenInvPart f) := by
    rw [map_add, LinearMap.add_apply, map_mul, mul_apply_eq_comp, mahlerAction_single, one_zsmul,
      substZPow_negOne_mahlerAction, substZPow_negOne_evenInvPart, map_add, map_add,
      LinearMap.add_apply]
  have hodd : mahlerAction (posToMahler (posPartMahler α) +
        MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler (negPartMahler α)) (oddInvPart f) =
      mahlerAction (posToMahler (posPartMahler α - negPartMahler α)) (oddInvPart f) := by
    rw [map_add, LinearMap.add_apply, map_mul, mul_apply_eq_comp, mahlerAction_single, one_zsmul,
      substZPow_negOne_mahlerAction, substZPow_negOne_oddInvPart, map_neg, map_sub, map_sub,
      LinearMap.sub_apply, sub_eq_add_neg]
  rw [heven, hodd]

/-- Splitting of the annihilator condition $\alpha f = 0$ into even and odd positive-algebra
components $(A + B)f_+ = 0$ and $(A - B)f_- = 0$. -/
theorem mahlerAction_eq_zero_iff_even_odd (α : MonoidAlgebra ℤ ℤ⁰) (f : RatFunc ℚ) :
    mahlerAction α f = 0 ↔
      mahlerAction (posToMahler (posPartMahler α + negPartMahler α)) (evenInvPart f) = 0 ∧
        mahlerAction (posToMahler (posPartMahler α - negPartMahler α)) (oddInvPart f) = 0 := by
  rw [mahlerAction_eq_add_even_odd]
  constructor
  · intro hsum
    have hinv := congrArg (substZPow negOneNonZeroInt) hsum
    rw [map_zero, map_add, substZPow_negOne_mahlerAction, substZPow_negOne_mahlerAction,
      substZPow_negOne_evenInvPart, substZPow_negOne_oddInvPart, map_neg] at hinv
    set u := mahlerAction (posToMahler (posPartMahler α + negPartMahler α)) (evenInvPart f)
    set v := mahlerAction (posToMahler (posPartMahler α - negPartMahler α)) (oddInvPart f)
    have h2u : (2 : RatFunc ℚ) * u = 0 := by linear_combination hsum + hinv
    have hu : u = 0 := (mul_eq_zero.mp h2u).resolve_left (by norm_num)
    have hv : v = 0 := by rw [hu, zero_add] at hsum; exact hsum
    exact ⟨hu, hv⟩
  · rintro ⟨hu, hv⟩
    rw [hu, hv, add_zero]

/-- If $f \in \mathbb{Q}(X) \setminus \mathbb{Q}$ is nonconstant and $\alpha f = 0$, then
$\alpha \in \langle [1] + [-1] \rangle \cup \langle [1] - [-1] \rangle$. -/
theorem mem_span_invSymmetry_of_mahlerAction_eq_zero {f : RatFunc ℚ}
    (hf : ¬ ∃ c : ℚ, f = RatFunc.C c) {α : MonoidAlgebra ℤ ℤ⁰}
    (hαf : mahlerAction α f = 0) :
    α ∈ Ideal.span {invSymmetryPlus} ∨ α ∈ Ideal.span {invSymmetryMinus} := by
  obtain ⟨heven, hodd⟩ := (mahlerAction_eq_zero_iff_even_odd α f).mp hαf
  by_cases hfp : ∃ c : ℚ, evenInvPart f = RatFunc.C c
  · rcases hfp with ⟨c₁, hc₁⟩
    have hfm : ¬ ∃ c : ℚ, oddInvPart f = RatFunc.C c := by
      rintro ⟨c₂, hc₂⟩
      exact hf ⟨c₁ + c₂, by rw [← evenInvPart_add_oddInvPart f, hc₁, hc₂, map_add]⟩
    have hsub := posMahler_eq_zero_of_mahlerAction_eq_zero hfm hodd
    left
    rw [mem_span_invSymmetryPlus_iff]
    exact sub_eq_zero.mp hsub
  · have hadd := posMahler_eq_zero_of_mahlerAction_eq_zero hfp heven
    right
    rw [mem_span_invSymmetryMinus_iff]
    exact eq_neg_of_add_eq_zero_left hadd

/-- If $f \in \mathbb{Q}(X) \setminus \mathbb{Q}$ satisfies $f_+ = 0$, then
$\mathrm{Ann}_{\mathbb{Z}[\mathbb{Z}^\circ]}(f) = \langle [1] + [-1] \rangle$. -/
theorem mahlerAnnihilator_of_evenInvPart_eq_zero {f : RatFunc ℚ}
    (hf : ¬ ∃ c : ℚ, f = RatFunc.C c) (hfp : evenInvPart f = 0) :
    mahlerAnnihilator f = Ideal.span {invSymmetryPlus} := by
  have hfm : ¬ ∃ c : ℚ, oddInvPart f = RatFunc.C c := by
    rintro ⟨c, hc⟩
    exact hf ⟨c, by rw [← evenInvPart_add_oddInvPart f, hfp, zero_add, hc]⟩
  ext α
  rw [mem_mahlerAnnihilator_iff, mahlerAction_eq_zero_iff_even_odd, hfp, map_zero,
    eq_self_iff_true, true_and, mem_span_invSymmetryPlus_iff]
  constructor
  · intro hodd
    exact sub_eq_zero.mp (posMahler_eq_zero_of_mahlerAction_eq_zero hfm hodd)
  · intro hAB
    rw [hAB, sub_self, map_zero, map_zero, LinearMap.zero_apply]

/-- If $f \in \mathbb{Q}(X) \setminus \mathbb{Q}$ satisfies $f_+ = c \in \mathbb{Q}^\times$, then
$\mathrm{Ann}_{\mathbb{Z}[\mathbb{Z}^\circ]}(f) = \ker(\epsilon)\,\langle [1] + [-1] \rangle$. -/
theorem mahlerAnnihilator_of_evenInvPart_eq_C_ne_zero {f : RatFunc ℚ}
    (hf : ¬ ∃ c : ℚ, f = RatFunc.C c) {c : ℚ} (hc0 : c ≠ 0) (hfp : evenInvPart f = RatFunc.C c) :
    mahlerAnnihilator f =
      Ideal.map posToMahler (RingHom.ker posAugmentation) * Ideal.span {invSymmetryPlus} := by
  have hfm : ¬ ∃ d : ℚ, oddInvPart f = RatFunc.C d := by
    rintro ⟨d, hd⟩
    exact hf ⟨c + d, by rw [← evenInvPart_add_oddInvPart f, hfp, hd, map_add]⟩
  have hmem_iff : ∀ α : MonoidAlgebra ℤ ℤ⁰, α ∈ mahlerAnnihilator f ↔
      posPartMahler α = negPartMahler α ∧ posPartMahler α ∈ RingHom.ker posAugmentation := by
    intro α
    rw [mem_mahlerAnnihilator_iff, mahlerAction_eq_zero_iff_even_odd, hfp,
      mahlerAction_posToMahler_C, RingHom.mem_ker]
    constructor
    · rintro ⟨heven, hodd⟩
      have hAB : posPartMahler α = negPartMahler α :=
        sub_eq_zero.mp (posMahler_eq_zero_of_mahlerAction_eq_zero hfm hodd)
      refine ⟨hAB, ?_⟩
      rw [hAB, map_add, zsmul_eq_mul] at heven
      have hCne : RatFunc.C c ≠ 0 := by
        intro h0
        have hinj : Function.Injective (RatFunc.C : ℚ →+* RatFunc ℚ) := RingHom.injective _
        exact hc0 (hinj (by simpa using h0))
      have hcast0 : ((posAugmentation (negPartMahler α) +
          posAugmentation (negPartMahler α) : ℤ) : RatFunc ℚ) = 0 :=
        (mul_eq_zero.mp heven).resolve_right hCne
      have hz0 : posAugmentation (negPartMahler α) + posAugmentation (negPartMahler α) = 0 :=
        Int.cast_eq_zero.mp hcast0
      rw [hAB]
      omega
    · rintro ⟨hAB, hker⟩
      refine ⟨?_, ?_⟩
      · rw [← hAB, map_add, hker, add_zero, zero_zsmul]
      · rw [hAB, sub_self, map_zero, map_zero, LinearMap.zero_apply]
  refine le_antisymm ?_ ?_
  · intro α hα
    obtain ⟨hAB, hker⟩ := (hmem_iff α).mp hα
    have hfactor : α = posToMahler (posPartMahler α) * invSymmetryPlus := by
      conv_lhs => rw [mahler_eq_posPart_add_negOne_mul_negPart α, ← hAB]
      rw [invSymmetryPlus_def, mul_add, ← MonoidAlgebra.one_def, mul_one,
        mul_comm (posToMahler (posPartMahler α))]
    rw [hfactor]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem posToMahler hker)
      (Ideal.subset_span rfl)
  · rw [Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨r, rfl⟩
    let K : Ideal (MonoidAlgebra ℤ ℤ⁰) :=
      { carrier := {z | z * (invSymmetryPlus * r) ∈ mahlerAnnihilator f}
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b) * (invSymmetryPlus * r) ∈ mahlerAnnihilator f
          rw [add_mul]
          exact (mahlerAnnihilator f).add_mem ha hb
        zero_mem' := by
          change 0 * (invSymmetryPlus * r) ∈ mahlerAnnihilator f
          rw [zero_mul]
          exact (mahlerAnnihilator f).zero_mem
        smul_mem' := fun s {a} ha ↦ by
          change (s * a) * (invSymmetryPlus * r) ∈ mahlerAnnihilator f
          rw [mul_assoc]
          exact (mahlerAnnihilator f).smul_mem s ha }
    have hle : Ideal.map posToMahler (RingHom.ker posAugmentation) ≤ K := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change posToMahler a * (invSymmetryPlus * r) ∈ mahlerAnnihilator f
      have hcomm : posToMahler a * (invSymmetryPlus * r) =
          r * (posToMahler a * invSymmetryPlus) := by ring
      rw [hcomm]
      refine (mahlerAnnihilator f).smul_mem r ((hmem_iff _).mpr ?_)
      have hdecomp : posToMahler a * invSymmetryPlus =
          posToMahler a + MonoidAlgebra.single negOneNonZeroInt 1 * posToMahler a := by
        rw [invSymmetryPlus_def, mul_add, ← MonoidAlgebra.one_def, mul_one,
          mul_comm (posToMahler a)]
      rw [hdecomp, posPartMahler_decomp, negPartMahler_decomp]
      exact ⟨rfl, ha⟩
    exact hle hx

/-- If $f \in \mathbb{Q}(X) \setminus \mathbb{Q}$ satisfies $f_- = 0$, then
$\mathrm{Ann}_{\mathbb{Z}[\mathbb{Z}^\circ]}(f) = \langle [1] - [-1] \rangle$. -/
theorem mahlerAnnihilator_of_oddInvPart_eq_zero {f : RatFunc ℚ}
    (hf : ¬ ∃ c : ℚ, f = RatFunc.C c) (hfm : oddInvPart f = 0) :
    mahlerAnnihilator f = Ideal.span {invSymmetryMinus} := by
  have hfp : ¬ ∃ c : ℚ, evenInvPart f = RatFunc.C c := by
    rintro ⟨c, hc⟩
    exact hf ⟨c, by rw [← evenInvPart_add_oddInvPart f, hfm, add_zero, hc]⟩
  ext α
  rw [mem_mahlerAnnihilator_iff, mahlerAction_eq_zero_iff_even_odd, hfm, map_zero,
    eq_self_iff_true, and_true, mem_span_invSymmetryMinus_iff]
  constructor
  · intro heven
    exact eq_neg_of_add_eq_zero_left (posMahler_eq_zero_of_mahlerAction_eq_zero hfp heven)
  · intro hAB
    rw [hAB, neg_add_cancel, map_zero, map_zero, LinearMap.zero_apply]

/-- If both $f_+$ and $f_-$ are nonconstant, then
$\mathrm{Ann}_{\mathbb{Z}[\mathbb{Z}^\circ]}(f) = 0$. -/
theorem mahlerAnnihilator_of_even_and_odd_nonconstant {f : RatFunc ℚ}
    (hfp : ¬ ∃ c : ℚ, evenInvPart f = RatFunc.C c)
    (hfm : ¬ ∃ c : ℚ, oddInvPart f = RatFunc.C c) :
    mahlerAnnihilator f = ⊥ := by
  ext α
  rw [mem_mahlerAnnihilator_iff, mahlerAction_eq_zero_iff_even_odd, Ideal.mem_bot]
  constructor
  · rintro ⟨heven, hodd⟩
    have hadd := posMahler_eq_zero_of_mahlerAction_eq_zero hfp heven
    have hsub := posMahler_eq_zero_of_mahlerAction_eq_zero hfm hodd
    have h2A : (2 : ℤ) • posPartMahler α = 0 := by
      rw [two_zsmul]
      calc posPartMahler α + posPartMahler α
          = (posPartMahler α + negPartMahler α) + (posPartMahler α - negPartMahler α) := by abel
        _ = 0 + 0 := by rw [hadd, hsub]
        _ = 0 := add_zero 0
    have hA0 : posPartMahler α = 0 := by
      ext p
      have hc := congrArg (fun x : MonoidAlgebra ℤ ℕ+ ↦ x.coeff p) h2A
      change (2 : ℤ) * (posPartMahler α).coeff p = 0 at hc
      exact (mul_eq_zero.mp hc).resolve_left (by decide)
    have hB0 : negPartMahler α = 0 := by rw [hA0, zero_add] at hadd; exact hadd
    rw [mahler_eq_posPart_add_negOne_mul_negPart α, hA0, hB0]
    simp
  · rintro rfl
    simp

/-- Exhaustive classification of the Mahler annihilator ideal
$\mathrm{Ann}_{\mathbb{Z}[\mathbb{Z}^\circ]}(f)$ for every nonconstant rational function
$f \in \mathbb{Q}(X) \setminus \mathbb{Q}$ according to its even and odd inversion parts $f_+$
and $f_-$. -/
theorem mahlerAnnihilator_classification {f : RatFunc ℚ}
    (hf : ¬ ∃ c : ℚ, f = RatFunc.C c) :
    (evenInvPart f = 0 ∧ mahlerAnnihilator f = Ideal.span {invSymmetryPlus}) ∨
      ((∃ c : ℚ, c ≠ 0 ∧ evenInvPart f = RatFunc.C c) ∧
        mahlerAnnihilator f =
          Ideal.map posToMahler (RingHom.ker posAugmentation) * Ideal.span {invSymmetryPlus}) ∨
      (oddInvPart f = 0 ∧ mahlerAnnihilator f = Ideal.span {invSymmetryMinus}) ∨
      ((¬ ∃ c : ℚ, evenInvPart f = RatFunc.C c) ∧
        (¬ ∃ c : ℚ, oddInvPart f = RatFunc.C c) ∧
        mahlerAnnihilator f = ⊥) := by
  by_cases hfp : ∃ c : ℚ, evenInvPart f = RatFunc.C c
  · rcases hfp with ⟨c, hc⟩
    by_cases hc0 : c = 0
    · subst hc0
      rw [map_zero] at hc
      exact Or.inl ⟨hc, mahlerAnnihilator_of_evenInvPart_eq_zero hf hc⟩
    · exact Or.inr (Or.inl ⟨⟨c, hc0, hc⟩,
        mahlerAnnihilator_of_evenInvPart_eq_C_ne_zero hf hc0 hc⟩)
  · by_cases hfm : ∃ c : ℚ, oddInvPart f = RatFunc.C c
    · rcases hfm with ⟨c, hc⟩
      have hc0 := oddInvPart_eq_C_imp_eq_zero hc
      subst hc0
      rw [map_zero] at hc
      exact Or.inr (Or.inr (Or.inl ⟨hc, mahlerAnnihilator_of_oddInvPart_eq_zero hf hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hfp, hfm,
        mahlerAnnihilator_of_even_and_odd_nonconstant hfp hfm⟩))

/-! ### Non-Vacuity Witnesses for the Four Inhabited Cases of Theorem A.6 -/

private lemma ratFunc_one_add_X_ne_zero : (1 + RatFunc.X : RatFunc ℚ) ≠ 0 := by
  have hEq : (1 + RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (X + 1) := by
    simp [add_comm]
  rw [hEq]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero 1)

private lemma ratFunc_one_sub_X_ne_zero : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := by
  have hEq : (1 - RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (-(X - 1)) := by
    simp [sub_eq_add_neg, add_comm]
  rw [hEq]
  exact RatFunc.algebraMap_ne_zero (neg_ne_zero.mpr (Polynomial.X_sub_C_ne_zero 1))

private lemma ratFunc_one_add_X_sq_ne_zero : (1 + RatFunc.X ^ 2 : RatFunc ℚ) ≠ 0 := by
  have hEq : (1 + RatFunc.X ^ 2 : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 + 1) := by
    simp [add_comm]
  rw [hEq]
  refine RatFunc.algebraMap_ne_zero fun h0 ↦ ?_
  have hev := congrArg (Polynomial.eval (0 : ℚ)) h0
  norm_num at hev

/-- The rational function $f(x) = (1 - x) / (1 + x)$ is nonconstant with $f_+ = 0$ and
$\mathrm{Ann}_{\mathbb{Z}[\mathbb{Z}^\circ]}(f) = \langle [1] + [-1] \rangle$. -/
theorem mahlerAnnihilator_witness_case1 :
    let f : RatFunc ℚ := (1 - RatFunc.X) / (1 + RatFunc.X)
    (¬ ∃ c : ℚ, f = RatFunc.C c) ∧
      evenInvPart f = 0 ∧
      mahlerAnnihilator f = Ideal.span {invSymmetryPlus} := by
  intro f
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hden : (1 + RatFunc.X : RatFunc ℚ) ≠ 0 := ratFunc_one_add_X_ne_zero
  have hdiv : f = algebraMap ℚ[X] (RatFunc ℚ) (1 - X) / algebraMap ℚ[X] (RatFunc ℚ) (1 + X) := by
    simp [f]
  have hcop : IsCoprime (1 - X : ℚ[X]) (1 + X) := by
    refine ⟨Polynomial.C (1 / 2), Polynomial.C (1 / 2), ?_⟩
    have hsum : (1 - X : ℚ[X]) + (1 + X) = Polynomial.C 2 := by
      rw [map_ofNat]; ring
    rw [← mul_add, hsum, ← map_mul]
    norm_num
  have hQne : (1 + X : ℚ[X]) ≠ 0 := by
    rw [add_comm]
    exact Polynomial.X_add_C_ne_zero (1 : ℚ)
  have hQdeg : (1 + X : ℚ[X]).natDegree = 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_X_add_C (1 : ℚ)
  have hnonconst : ¬ ∃ c : ℚ, f = RatFunc.C c := by
    rw [hdiv]
    exact RatFunc.div_ne_C_of_isCoprime hcop hQne (by rw [hQdeg]; omega)
  have hinv : substZPow negOneNonZeroInt f = -f := by
    have hmul : (1 + (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X = 1 + RatFunc.X := by
      rw [add_mul, one_mul, inv_mul_cancel₀ hX, add_comm]
    have hinv_den : (1 + (RatFunc.X : RatFunc ℚ)⁻¹) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul; exact hden hmul.symm
    dsimp [f]
    rw [map_div₀, map_sub, map_add, map_one, substZPow_X, coe_negOneNonZeroInt, zpow_neg_one,
      ← neg_div, div_eq_div_iff hinv_den hden]
    have h1 : (1 - (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X = -(1 - RatFunc.X) := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hX]; ring
    apply mul_right_cancel₀ hX
    calc (1 - (RatFunc.X : RatFunc ℚ)⁻¹) * (1 + RatFunc.X) * RatFunc.X
        = ((1 - (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X) * (1 + RatFunc.X) := by ring
      _ = -(1 - RatFunc.X) * ((1 + (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X) := by rw [h1, hmul]
      _ = -(1 - RatFunc.X) * (1 + (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X := by ring
  have heven : evenInvPart f = 0 := by
    rw [evenInvPart_def, RatFunc.smul_eq_C_mul, hinv, add_neg_cancel, mul_zero]
  exact ⟨hnonconst, heven, mahlerAnnihilator_of_evenInvPart_eq_zero hnonconst heven⟩

/-- The rational function $f(x) = x / (1 - x)$ is nonconstant with $f_+ = -1/2 \neq 0$ and
$\mathrm{Ann}_{\mathbb{Z}[\mathbb{Z}^\circ]}(f) = \ker(\epsilon)\,\langle [1] + [-1] \rangle$. -/
theorem mahlerAnnihilator_witness_case2 :
    let f : RatFunc ℚ := RatFunc.X / (1 - RatFunc.X)
    (¬ ∃ c : ℚ, f = RatFunc.C c) ∧
      evenInvPart f = RatFunc.C (-1 / 2) ∧
      mahlerAnnihilator f =
        Ideal.map posToMahler (RingHom.ker posAugmentation) * Ideal.span {invSymmetryPlus} := by
  intro f
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hden : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := ratFunc_one_sub_X_ne_zero
  have hdiv : f = algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) (1 - X) := by
    simp [f]
  have hcop : IsCoprime (X : ℚ[X]) (1 - X) := ⟨1, 1, by ring⟩
  have hQne : (1 - X : ℚ[X]) ≠ 0 := by
    have hEq : (1 - X : ℚ[X]) = -(X - 1) := by ring
    rw [hEq]
    exact neg_ne_zero.mpr (Polynomial.X_sub_C_ne_zero 1)
  have hnonconst : ¬ ∃ c : ℚ, f = RatFunc.C c := by
    rw [hdiv]
    exact RatFunc.div_ne_C_of_isCoprime hcop hQne (by rw [Polynomial.natDegree_X]; omega)
  have hadd : f + substZPow negOneNonZeroInt f = -1 := by
    have hmul : (1 - (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X = -(1 - RatFunc.X) := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hX]; ring
    have hinv_den : (1 - (RatFunc.X : RatFunc ℚ)⁻¹) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul; exact hden (neg_eq_zero.mp hmul.symm)
    have hsub : (RatFunc.X : RatFunc ℚ)⁻¹ / (1 - (RatFunc.X : RatFunc ℚ)⁻¹) =
        -1 / (1 - RatFunc.X) := by
      rw [div_eq_div_iff hinv_den hden]
      apply mul_right_cancel₀ hX
      calc (RatFunc.X : RatFunc ℚ)⁻¹ * (1 - RatFunc.X) * RatFunc.X
          = ((RatFunc.X : RatFunc ℚ)⁻¹ * RatFunc.X) * (1 - RatFunc.X) := by ring
        _ = 1 - RatFunc.X := by rw [inv_mul_cancel₀ hX, one_mul]
        _ = -1 * (-(1 - RatFunc.X)) := by ring
        _ = -1 * ((1 - (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X) := by rw [hmul]
        _ = -1 * (1 - (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X := by ring
    dsimp [f]
    rw [map_div₀, map_sub, map_one, substZPow_X, coe_negOneNonZeroInt, zpow_neg_one, hsub,
      ← add_div, div_eq_iff hden]
    ring
  have heven : evenInvPart f = RatFunc.C (-1 / 2) := by
    rw [evenInvPart_def, RatFunc.smul_eq_C_mul, hadd, mul_neg_one, ← map_neg]
    norm_num
  exact ⟨hnonconst, heven,
    mahlerAnnihilator_of_evenInvPart_eq_C_ne_zero hnonconst (by norm_num) heven⟩

/-- The rational function $f(x) = x / (1 + x^2)$ is nonconstant with $f_- = 0$ and
$\mathrm{Ann}_{\mathbb{Z}[\mathbb{Z}^\circ]}(f) = \langle [1] - [-1] \rangle$. -/
theorem mahlerAnnihilator_witness_case3 :
    let f : RatFunc ℚ := RatFunc.X / (1 + RatFunc.X ^ 2)
    (¬ ∃ c : ℚ, f = RatFunc.C c) ∧
      oddInvPart f = 0 ∧
      mahlerAnnihilator f = Ideal.span {invSymmetryMinus} := by
  intro f
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hden : (1 + RatFunc.X ^ 2 : RatFunc ℚ) ≠ 0 := ratFunc_one_add_X_sq_ne_zero
  have hdiv : f = algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 + 1) := by
    simp [f, add_comm]
  have hQne : (X ^ 2 + 1 : ℚ[X]) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval (0 : ℚ)) h0
    norm_num at hev
  have hQdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
  have hnonconst : ¬ ∃ c : ℚ, f = RatFunc.C c := by
    rw [hdiv]
    exact RatFunc.div_ne_C_of_natDegree_ne Polynomial.X_ne_zero hQne
      (by rw [Polynomial.natDegree_X, hQdeg]; omega)
  have hinv : substZPow negOneNonZeroInt f = f := by
    have hmul : (1 + ((RatFunc.X : RatFunc ℚ)⁻¹) ^ 2) * RatFunc.X ^ 2 = 1 + RatFunc.X ^ 2 := by
      rw [add_mul, one_mul, ← mul_pow, inv_mul_cancel₀ hX, one_pow, add_comm]
    have hinv_den : (1 + ((RatFunc.X : RatFunc ℚ)⁻¹) ^ 2) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul; exact hden hmul.symm
    dsimp [f]
    rw [map_div₀, map_add, map_one, map_pow, substZPow_X, coe_negOneNonZeroInt, zpow_neg_one,
      div_eq_div_iff hinv_den hden]
    apply mul_right_cancel₀ (pow_ne_zero 2 hX)
    calc (RatFunc.X : RatFunc ℚ)⁻¹ * (1 + RatFunc.X ^ 2) * RatFunc.X ^ 2
        = ((RatFunc.X : RatFunc ℚ)⁻¹ * RatFunc.X) * RatFunc.X * (1 + RatFunc.X ^ 2) := by ring
      _ = RatFunc.X * ((1 + ((RatFunc.X : RatFunc ℚ)⁻¹) ^ 2) * RatFunc.X ^ 2) := by
          rw [inv_mul_cancel₀ hX, one_mul, hmul]
      _ = RatFunc.X * (1 + ((RatFunc.X : RatFunc ℚ)⁻¹) ^ 2) * RatFunc.X ^ 2 := by ring
  have hodd : oddInvPart f = 0 := by
    rw [oddInvPart_def, RatFunc.smul_eq_C_mul, hinv, sub_self, mul_zero]
  exact ⟨hnonconst, hodd, mahlerAnnihilator_of_oddInvPart_eq_zero hnonconst hodd⟩

/-- The rational function $f(x) = x$ has both $f_+(x) = (x^2 + 1) / (2x)$ and
$f_-(x) = (x^2 - 1) / (2x)$ nonconstant, with $\mathrm{Ann}_{\mathbb{Z}[\mathbb{Z}^\circ]}(x) =
0$. -/
theorem mahlerAnnihilator_witness_case5 :
    (¬ ∃ c : ℚ, evenInvPart RatFunc.X = RatFunc.C c) ∧
      (¬ ∃ c : ℚ, oddInvPart RatFunc.X = RatFunc.C c) ∧
      mahlerAnnihilator RatFunc.X = ⊥ := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2X_ne : (Polynomial.C (2 : ℚ) * X : ℚ[X]) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) Polynomial.X_ne_zero
  have h2X_deg : (Polynomial.C (2 : ℚ) * X : ℚ[X]).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
  have h2X_rat : (2 : RatFunc ℚ) * RatFunc.X ≠ 0 :=
    mul_ne_zero (by norm_num) hX
  have hChalf : RatFunc.C (1 / 2 : ℚ) = (2 : RatFunc ℚ)⁻¹ := by
    rw [map_div₀, map_one, map_ofNat, one_div]
  have hC2 : RatFunc.C (2 : ℚ) = (2 : RatFunc ℚ) := by simp
  have heven_eq : evenInvPart RatFunc.X =
      algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 + 1) /
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C 2 * X) := by
    rw [evenInvPart_def, RatFunc.smul_eq_C_mul, substZPow_X, coe_negOneNonZeroInt, zpow_neg_one,
      map_add, map_pow, map_one, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C, hC2, hChalf,
      eq_div_iff h2X_rat]
    have hinv : (RatFunc.X : RatFunc ℚ)⁻¹ * RatFunc.X = 1 := inv_mul_cancel₀ hX
    have h2inv : (2 : RatFunc ℚ)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
    calc (2 : RatFunc ℚ)⁻¹ * (RatFunc.X + RatFunc.X⁻¹) * (2 * RatFunc.X)
        = ((2 : RatFunc ℚ)⁻¹ * 2) * (RatFunc.X ^ 2 + (RatFunc.X⁻¹ * RatFunc.X)) := by ring
      _ = RatFunc.X ^ 2 + 1 := by rw [h2inv, hinv, one_mul]
  have hodd_eq : oddInvPart RatFunc.X =
      algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 - 1) /
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C 2 * X) := by
    rw [oddInvPart_def, RatFunc.smul_eq_C_mul, substZPow_X, coe_negOneNonZeroInt, zpow_neg_one,
      map_sub, map_pow, map_one, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C, hC2, hChalf,
      eq_div_iff h2X_rat]
    have hinv : (RatFunc.X : RatFunc ℚ)⁻¹ * RatFunc.X = 1 := inv_mul_cancel₀ hX
    have h2inv : (2 : RatFunc ℚ)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
    calc (2 : RatFunc ℚ)⁻¹ * (RatFunc.X - RatFunc.X⁻¹) * (2 * RatFunc.X)
        = ((2 : RatFunc ℚ)⁻¹ * 2) * (RatFunc.X ^ 2 - (RatFunc.X⁻¹ * RatFunc.X)) := by ring
      _ = RatFunc.X ^ 2 - 1 := by rw [h2inv, hinv, one_mul]
  have hp1_ne : (X ^ 2 + 1 : ℚ[X]) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval (0 : ℚ)) h0; norm_num at hev
  have hp1_deg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
  have hm1_ne : (X ^ 2 - 1 : ℚ[X]) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval (0 : ℚ)) h0; norm_num at hev
  have hm1_deg : (X ^ 2 - 1 : ℚ[X]).natDegree = 2 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hfp : ¬ ∃ c : ℚ, evenInvPart RatFunc.X = RatFunc.C c := by
    rw [heven_eq]
    exact RatFunc.div_ne_C_of_natDegree_ne hp1_ne h2X_ne (by rw [hp1_deg, h2X_deg]; omega)
  have hfm : ¬ ∃ c : ℚ, oddInvPart RatFunc.X = RatFunc.C c := by
    rw [hodd_eq]
    exact RatFunc.div_ne_C_of_natDegree_ne hm1_ne h2X_ne (by rw [hm1_deg, h2X_deg]; omega)
  exact ⟨hfp, hfm, mahlerAnnihilator_of_even_and_odd_nonconstant hfp hfm⟩

end Papers.arxiv_2606_02324
