module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madjid Mirzavaziri, Daniel Yaqubi, "Cyclic
   Latin Eulerian Numbers", arXiv:2609.28808, https://arxiv.org/abs/2609.28808. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Fin.Rev
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2609_28808.CyclicInventory

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetries, Polynomial Recovery, and Total Mass of Cyclic Difference Inventories

Translation divisibility, polynomial and Laurent-polynomial recovery of `cyclicTotalAscentPoly`
from `directedInventoryPoly`, path-reversal involution and palindromic symmetry, total-mass and
homogeneity identities, and multiplicative unit-group symmetries of `directedInventory` and
`directedInventoryPoly`.

## Main declarations

- **Translation divisibility**: `Papers.arxiv_2609_28808.cyclicDiff_addRight_mul`,
  `Papers.arxiv_2609_28808.cyclicDiffProfile_addRight_mul`,
  `Papers.arxiv_2609_28808.totalAscent_cyclicLatinSquare_addRight_mul`,
  `Papers.arxiv_2609_28808.addRight_mul_injective`,
  `Papers.arxiv_2609_28808.card_image_addRight_mul`,
  `Papers.arxiv_2609_28808.dvd_directedInventory`.
- **Polynomial and Laurent evaluations**:
  `Papers.arxiv_2609_28808.cyclicTotalAscentPoly_eq_X_pow_mul_aeval_directedInventoryPoly`,
  `Papers.arxiv_2609_28808.toLaurent_cyclicTotalAscentPoly_eq_T_mul_aeval_directedInventoryPoly`.
- **Reversal involution and palindromic symmetry**:
  `Papers.arxiv_2609_28808.cyclicDiff_mul_revPerm`,
  `Papers.arxiv_2609_28808.cyclicDiffProfile_mul_revPerm`,
  `Papers.arxiv_2609_28808.totalAscent_cyclicLatinSquare_mul_revPerm_add`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_sub_symm`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_nat_symm`,
  `Papers.arxiv_2609_28808.dvd_cyclicTotalAscentCount`.
- **Total mass and homogeneity**:
  `Papers.arxiv_2609_28808.sum_piFinset_directedInventory`,
  `Papers.arxiv_2609_28808.eval_one_directedInventoryPoly`,
  `Papers.arxiv_2609_28808.eval_one_cyclicColAscentPoly`,
  `Papers.arxiv_2609_28808.sum_piFinset_cyclicLatinEulerian`,
  `Papers.arxiv_2609_28808.isHomogeneous_directedInventoryPoly`,
  `Papers.arxiv_2609_28808.aeval_smul_directedInventoryPoly`.
- **Multiplicative unit-group symmetries**: `Papers.arxiv_2609_28808.unitDiffEquiv`,
  `Papers.arxiv_2609_28808.unitDiffEquiv_def`,
  `Papers.arxiv_2609_28808.unitDiffEquiv_apply_val`,
  `Papers.arxiv_2609_28808.unitDiffEquiv_symm`,
  `Papers.arxiv_2609_28808.cast_unitDiffEquiv_succ_zmod`,
  `Papers.arxiv_2609_28808.unitDiffEquiv_neg_one`,
  `Papers.arxiv_2609_28808.directedInventory_comp_unitDiffEquiv`,
  `Papers.arxiv_2609_28808.rename_unitDiffEquiv_directedInventoryPoly`,
  `Papers.arxiv_2609_28808.rename_revPerm_directedInventoryPoly`.

## Source correspondence

`CLEN.tex`, Section 3:
- `\label{thm:cyclic-div}` (lines 177–182): `Papers.arxiv_2609_28808.cyclicDiff_addRight_mul`,
  `Papers.arxiv_2609_28808.cyclicDiffProfile_addRight_mul`,
  `Papers.arxiv_2609_28808.addRight_mul_injective`,
  `Papers.arxiv_2609_28808.card_image_addRight_mul`,
  `Papers.arxiv_2609_28808.dvd_directedInventory`.
- `\label{thm:cyclic-ascent-inventory}` (lines 183–212):
  `Papers.arxiv_2609_28808.cyclicTotalAscentPoly_eq_X_pow_mul_aeval_directedInventoryPoly`,
  `Papers.arxiv_2609_28808.toLaurent_cyclicTotalAscentPoly_eq_T_mul_aeval_directedInventoryPoly`.
- `\label{prop:cyclic-symmetry-divisibility}` (lines 213–225):
  `Papers.arxiv_2609_28808.cyclicDiff_mul_revPerm`,
  `Papers.arxiv_2609_28808.cyclicDiffProfile_mul_revPerm`,
  `Papers.arxiv_2609_28808.totalAscent_cyclicLatinSquare_mul_revPerm_add`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_sub_symm`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_nat_symm`,
  `Papers.arxiv_2609_28808.dvd_cyclicTotalAscentCount`.
- `\label{prop:cyclic-mass}` (lines 257–273):
  `Papers.arxiv_2609_28808.sum_piFinset_directedInventory`,
  `Papers.arxiv_2609_28808.eval_one_directedInventoryPoly`,
  `Papers.arxiv_2609_28808.eval_one_cyclicColAscentPoly`,
  `Papers.arxiv_2609_28808.sum_piFinset_cyclicLatinEulerian`,
  `Papers.arxiv_2609_28808.isHomogeneous_directedInventoryPoly`,
  `Papers.arxiv_2609_28808.aeval_smul_directedInventoryPoly`.
- `\label{prop:cyclic-symmetry}` (lines 275–294):
  `Papers.arxiv_2609_28808.unitDiffEquiv`, `Papers.arxiv_2609_28808.unitDiffEquiv_neg_one`,
  `Papers.arxiv_2609_28808.directedInventory_comp_unitDiffEquiv`,
  `Papers.arxiv_2609_28808.rename_unitDiffEquiv_directedInventoryPoly`,
  `Papers.arxiv_2609_28808.rename_revPerm_directedInventoryPoly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28808

open LatinSquare
open scoped Papers.arxiv_2609_28808

/-! ### Translation action and divisibility of inventory fibers -/

section TranslationDivisibility

private lemma eq_of_cast_zmod_eq {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

private lemma cyclicDiff_eq_of_cast_zmod_eq {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)}
    {j : Fin (n - 1)}
    (h : ((cyclicDiff π₁ j : ℕ) : ZMod n) = ((cyclicDiff π₂ j : ℕ) : ZMod n)) :
    cyclicDiff π₁ j = cyclicDiff π₂ j := by
  have hj : j.val < n - 1 := j.isLt
  have h₁ : cyclicDiff π₁ j ≤ n - 1 := cyclicDiff_le_pred π₁ j
  have h₂ : cyclicDiff π₂ j ≤ n - 1 := cyclicDiff_le_pred π₂ j
  exact eq_of_cast_zmod_eq (n := n) (by omega) (by omega) h

private lemma cast_val_add_zmod {n : ℕ} (x y : Fin n) :
    ((x + y).val : ZMod n) = (x.val : ZMod n) + (y.val : ZMod n) := by
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]

/-- Translating all values of `π` by `+ t` in `Fin n` preserves every successive directed cyclic
difference. -/
@[simp]
theorem cyclicDiff_addRight_mul {n : ℕ} [NeZero n] (t : Fin n) (π : Equiv.Perm (Fin n))
    (j : Fin (n - 1)) : cyclicDiff (Equiv.addRight t * π) j = cyclicDiff π j := by
  apply cyclicDiff_eq_of_cast_zmod_eq
  rw [cast_cyclicDiff_zmod, cast_cyclicDiff_zmod]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight, cast_val_add_zmod]
  ring

/-- Translating all values of `π` by `+ t` in `Fin n` preserves its directed cyclic difference
profile. -/
@[simp]
theorem cyclicDiffProfile_addRight_mul {n : ℕ} [NeZero n] (t : Fin n)
    (π : Equiv.Perm (Fin n)) :
    cyclicDiffProfile (Equiv.addRight t * π) = cyclicDiffProfile π := by
  ext d; simp only [cyclicDiffProfile_def, cyclicDiff_addRight_mul]

/-- Translating all values of `π` by `+ t` in `Fin n` preserves the total ascent of
`cyclicLatinSquare π`. -/
@[simp]
theorem totalAscent_cyclicLatinSquare_addRight_mul {n : ℕ} [NeZero n] (t : Fin n)
    (π : Equiv.Perm (Fin n)) :
    totalAscent (cyclicLatinSquare (Equiv.addRight t * π)) =
      totalAscent (cyclicLatinSquare π) := by
  simp only [totalAscent_cyclicLatinSquare_eq_sub_sum_cyclicDiff, cyclicDiff_addRight_mul]

/-- Freeness of the modular translation action `t ↦ Equiv.addRight t * π` on `Equiv.Perm (Fin n)`.
-/
theorem addRight_mul_injective {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    Function.Injective (fun t : Fin n ↦ Equiv.addRight t * π) := by
  intro t₁ t₂ h
  have h0 := Equiv.Perm.ext_iff.mp h (π.symm 0)
  simpa only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.apply_symm_apply,
    Equiv.coe_addRight, zero_add] using h0

/-- For `n ≠ 0`, the translation orbit `{Equiv.addRight t * π | t : Fin n}` of any permutation
`π : Equiv.Perm (Fin n)` has cardinality `n`. -/
theorem card_image_addRight_mul {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    (Finset.univ.image fun t : Fin n ↦ Equiv.addRight t * π).card = n := by
  rw [Finset.card_image_of_injective _ (addRight_mul_injective π), Finset.card_univ,
    Fintype.card_fin]

/-- For `1 ≤ n` and every multiplicity vector `m : Fin (n - 1) → ℕ`, `n` divides the directed
cyclic difference inventory `directedInventory n m`. -/
theorem dvd_directedInventory {n : ℕ} (hn : 1 ≤ n) (m : Fin (n - 1) → ℕ) :
    n ∣ directedInventory n m := by
  have : NeZero n := ⟨by omega⟩
  rw [directedInventory_def]
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ cyclicDiffProfile π = m
  let S₀ := S.filter fun π ↦ π 0 = 0
  suffices hcard : S.card = n * S₀.card from ⟨S₀.card, hcard⟩
  rw [show n * S₀.card = ((Finset.univ : Finset (Fin n)) ×ˢ S₀).card by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]]
  symm
  refine Finset.card_bij (fun p _ ↦ Equiv.addRight p.1 * p.2) ?_ ?_ ?_
  · rintro ⟨t, π₀⟩ hp
    have hπ₀ : cyclicDiffProfile π₀ = m :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [cyclicDiffProfile_addRight_mul, hπ₀]⟩
  · rintro ⟨t₁, π₁⟩ hp₁ ⟨t₂, π₂⟩ hp₂ hEq
    have h₁0 : π₁ 0 = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
    have h₂0 : π₂ 0 = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
    have ht : t₁ = t₂ := by
      have h0 := Equiv.Perm.ext_iff.mp hEq 0
      simpa only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight, h₁0, h₂0,
        zero_add] using h0
    subst ht; exact Prod.ext rfl (mul_left_cancel hEq)
  · intro π hπ
    have hm : cyclicDiffProfile π = m := (Finset.mem_filter.mp hπ).2
    refine ⟨(π 0, Equiv.addRight (-π 0) * π), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩⟩,
      by ext i; simp⟩
    rw [cyclicDiffProfile_addRight_mul, hm]

end TranslationDivisibility

/-! ### Recovery of the total-ascent polynomial from the inventory polynomial -/

section InventoryPolynomialEvaluation

/-- For `1 ≤ n`, the univariate cyclic total-ascent polynomial `cyclicTotalAscentPoly n` equals
$X^{n-1} \Gamma_n(X^{n-2}, X^{n-3}, \dots, X, 1)$. -/
theorem cyclicTotalAscentPoly_eq_X_pow_mul_aeval_directedInventoryPoly {n : ℕ} (hn : 1 ≤ n) :
    cyclicTotalAscentPoly n =
      Polynomial.X ^ (n - 1) *
        MvPolynomial.aeval
          (fun d : Fin (n - 1) ↦ (Polynomial.X : Polynomial ℤ) ^ (n - 2 - d.val))
          (directedInventoryPoly n) := by
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · rw [cyclicTotalAscentPoly_def, directedInventoryPoly_def, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have htot : totalAscent (cyclicLatinSquare π) = 0 := by
      have hle := totalAscent_le_sq_pred (cyclicLatinSquare π) (by omega); omega
    rw [htot]; simp
  · rw [cyclicTotalAscentPoly_def, directedInventoryPoly_def, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [map_prod]; simp_rw [map_pow, MvPolynomial.aeval_X, ← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1
    have hadd := totalAscent_cyclicLatinSquare_add_inventory π
    have hsum :
        (∑ d : Fin (n - 1), (n - 2 - d.val) * cyclicDiffProfile π d) +
          ∑ d : Fin (n - 1), (d.val + 1) * cyclicDiffProfile π d = (n - 1) * (n - 1) := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ d : Fin (n - 1),
          (n - 2 - d.val) * cyclicDiffProfile π d + (d.val + 1) * cyclicDiffProfile π d =
            (n - 1) * cyclicDiffProfile π d := fun d ↦ by
        rw [← add_mul]; have hd := d.isLt; exact congrArg (· * cyclicDiffProfile π d) (by omega)
      simp_rw [hterm]; rw [← Finset.mul_sum, sum_cyclicDiffProfile]
    have hmul : (n - 1) + (n - 1) * (n - 1) = n * (n - 1) := by
      rcases n with _ | k
      · omega
      · simp [Nat.succ_mul, add_comm]
    omega

private lemma prod_laurent_T {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, (LaurentPolynomial.T (f i) : LaurentPolynomial ℤ)) =
      LaurentPolynomial.T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, LaurentPolynomial.T_add]

/-- Laurent-polynomial evaluation identity
$\mathcal{T}_n^c(T) = T^{n(n-1)} \Gamma_n(T^{-1}, T^{-2}, \dots, T^{-(n-1)})$ in
`LaurentPolynomial ℤ`. -/
theorem toLaurent_cyclicTotalAscentPoly_eq_T_mul_aeval_directedInventoryPoly (n : ℕ) :
    Polynomial.toLaurent (cyclicTotalAscentPoly n) =
      LaurentPolynomial.T ((n * (n - 1) : ℕ) : ℤ) *
        MvPolynomial.aeval
          (fun d : Fin (n - 1) ↦
            (LaurentPolynomial.T (-((d.val + 1 : ℕ) : ℤ)) : LaurentPolynomial ℤ))
          (directedInventoryPoly n) := by
  rw [cyclicTotalAscentPoly_def, directedInventoryPoly_def, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Polynomial.toLaurent_X_pow, map_prod]
  simp_rw [map_pow, MvPolynomial.aeval_X, LaurentPolynomial.T_pow]
  rw [prod_laurent_T, ← LaurentPolynomial.T_add]; congr 1
  have hadd := congrArg (Nat.cast (R := ℤ)) (totalAscent_cyclicLatinSquare_add_inventory π)
  push_cast at hadd ⊢
  have hneg :
      (∑ x : Fin (n - 1), (cyclicDiffProfile π x : ℤ) * -((x.val : ℤ) + 1)) =
        -(∑ d : Fin (n - 1), ((d.val : ℤ) + 1) * (cyclicDiffProfile π d : ℤ)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

end InventoryPolynomialEvaluation

/-! ### Reversal involution, palindromic symmetry, and total-ascent divisibility -/

section ReversalSymmetry

/-- Reversing a permutation via `π * Fin.revPerm` replaces each directed cyclic difference
`cyclicDiff π j.rev` by its complement `n - cyclicDiff π j.rev`. -/
theorem cyclicDiff_mul_revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    cyclicDiff (π * Fin.revPerm) j = n - cyclicDiff π j.rev := by
  have hj : j.val < n - 1 := j.isLt
  have h1 : 1 ≤ cyclicDiff π j.rev := one_le_cyclicDiff π j.rev
  have h2 : cyclicDiff π j.rev ≤ n - 1 := cyclicDiff_le_pred π j.rev
  have hle : cyclicDiff (π * Fin.revPerm) j ≤ n - 1 := cyclicDiff_le_pred _ _
  apply eq_of_cast_zmod_eq (n := n) (by omega) (by omega)
  rw [cast_cyclicDiff_zmod, Nat.cast_sub (by omega), CharP.cast_eq_zero (ZMod n) n, zero_sub,
    cast_cyclicDiff_zmod]
  have hjr : j.rev.val = n - 1 - (j.val + 1) := Fin.val_rev j
  have hi₀ : (Fin.revPerm (⟨j.val, by omega⟩ : Fin n)) = ⟨j.rev.val + 1, by omega⟩ := by
    ext; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  have hi₁ : (Fin.revPerm (⟨j.val + 1, by omega⟩ : Fin n)) = ⟨j.rev.val, by omega⟩ := by
    ext; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, hi₀, hi₁]; ring

/-- Reversing a permutation via `π * Fin.revPerm` reverses its directed cyclic difference profile:
`cyclicDiffProfile (π * Fin.revPerm) d = cyclicDiffProfile π d.rev`. -/
theorem cyclicDiffProfile_mul_revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin (n - 1)) :
    cyclicDiffProfile (π * Fin.revPerm) d = cyclicDiffProfile π d.rev := by
  rw [cyclicDiffProfile_def, cyclicDiffProfile_def]
  refine Finset.card_bij (fun j _ ↦ j.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
  · intro j hj
    have hmem := (Finset.mem_filter.mp hj).2; rw [cyclicDiff_mul_revPerm] at hmem
    have h1 := one_le_cyclicDiff π j.rev; have h2 := cyclicDiff_le_pred π j.rev
    have hd := d.isLt
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; simp only [Fin.val_rev]; omega
  · intro j hj
    have hmem := (Finset.mem_filter.mp hj).2; have hd := d.isLt
    refine ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev j⟩
    rw [cyclicDiff_mul_revPerm, Fin.rev_rev, hmem]; simp only [Fin.val_rev]; omega

/-- Path reversal `π * Fin.revPerm` reflects the total ascent across `n * (n - 1)`. -/
theorem totalAscent_cyclicLatinSquare_mul_revPerm_add {n : ℕ} (π : Equiv.Perm (Fin n)) :
    totalAscent (cyclicLatinSquare (π * Fin.revPerm)) +
      totalAscent (cyclicLatinSquare π) = n * (n - 1) := by
  have hrev : totalAscent (cyclicLatinSquare (π * Fin.revPerm)) =
      ∑ j : Fin (n - 1), cyclicDiff π j := by
    rw [totalAscent_eq_sum_row_pairs]
    simp_rw [card_filter_col_ascent_cyclicLatinSquare, cyclicDiff_mul_revPerm]
    have hsub : ∀ j : Fin (n - 1), n - (n - cyclicDiff π j.rev) = cyclicDiff π j.rev := fun j ↦ by
      have hle := cyclicDiff_le_pred π j.rev; omega
    simp_rw [hsub]; exact Equiv.sum_comp Fin.revPerm (fun j ↦ cyclicDiff π j)
  rw [hrev, add_comm]; exact totalAscent_cyclicLatinSquare_add_sum_cyclicDiff π

private lemma mul_cast_pred_int (n : ℕ) :
    ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  rcases n with _ | k <;> simp

/-- Palindromic symmetry $T_n^c(m) = T_n^c(n(n - 1) - m)$ of the cyclic total-ascent distribution
for all `n : ℕ` and `m : ℤ`. -/
theorem cyclicTotalAscentCount_sub_symm (n : ℕ) (m : ℤ) :
    cyclicTotalAscentCount n m = cyclicTotalAscentCount n ((n * (n - 1) : ℤ) - m) := by
  rw [cyclicTotalAscentCount_def, cyclicTotalAscentCount_def]
  refine Finset.card_bij (fun π _ ↦ π * Fin.revPerm) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
  · intro π hπ
    have hm : (totalAscent (cyclicLatinSquare π) : ℤ) = m := (Finset.mem_filter.mp hπ).2
    have hsum := congrArg (Nat.cast (R := ℤ)) (totalAscent_cyclicLatinSquare_mul_revPerm_add π)
    rw [Nat.cast_add, mul_cast_pred_int] at hsum
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  · intro π hπ
    have hm : (totalAscent (cyclicLatinSquare π) : ℤ) = (n * (n - 1) : ℤ) - m :=
      (Finset.mem_filter.mp hπ).2
    have hinv : π * Fin.revPerm * Fin.revPerm = π := by ext i; simp
    have hsum := congrArg (Nat.cast (R := ℤ))
      (totalAscent_cyclicLatinSquare_mul_revPerm_add (π * Fin.revPerm))
    rw [hinv, Nat.cast_add, mul_cast_pred_int] at hsum
    exact ⟨π * Fin.revPerm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, hinv⟩

/-- Natural-number form of palindromic symmetry for `m ≤ n * (n - 1)`. -/
theorem cyclicTotalAscentCount_nat_symm {n m : ℕ} (hm : m ≤ n * (n - 1)) :
    cyclicTotalAscentCount n m = cyclicTotalAscentCount n ((n * (n - 1) - m : ℕ) : ℤ) := by
  rw [Nat.cast_sub hm, mul_cast_pred_int]; exact cyclicTotalAscentCount_sub_symm n m

/-- For `1 ≤ n` and every `m : ℤ`, `n` divides `cyclicTotalAscentCount n m`. -/
theorem dvd_cyclicTotalAscentCount {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    n ∣ cyclicTotalAscentCount n m := by
  rw [cyclicTotalAscentCount_eq_sum_directedInventory]
  exact Finset.dvd_sum fun μ _ ↦ dvd_directedInventory hn μ

end ReversalSymmetry

/-! ### Total mass and degree-`(n - 1)` homogeneity -/

section MassAndHomogeneity

/-- Summing `directedInventory n m` over all bounded multiplicity vectors
`m : Fin (n - 1) → {0, ..., n - 1}` yields `n!`. -/
theorem sum_piFinset_directedInventory (n : ℕ) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin (n - 1) ↦ Finset.range n),
      directedInventory n m = n.factorial := by
  rw [← sum_directedInventory_support n]; symm
  refine Finset.sum_subset ?_ ?_
  · intro m hm; rw [directedInventorySupport_def, Finset.mem_image] at hm
    rcases hm with ⟨π, _, rfl⟩
    exact Fintype.mem_piFinset.mpr fun d ↦ Finset.mem_range.mpr (cyclicDiffProfile_lt π d)
  · intro m _ hm; rw [mem_directedInventorySupport_iff, not_lt, Nat.le_zero] at hm; exact hm

/-- Evaluating `directedInventoryPoly n` at the all-ones vector `(1, ..., 1)` yields `n!`. -/
theorem eval_one_directedInventoryPoly (n : ℕ) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (directedInventoryPoly n) = n.factorial := by
  rw [directedInventoryPoly_def, map_sum]
  simp only [map_prod, map_pow, MvPolynomial.eval_X, one_pow, Finset.prod_const_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Int.nsmul_eq_mul,
    mul_one]

/-- Evaluating `cyclicColAscentPoly n` at the all-ones vector `(1, ..., 1)` yields `n!`. -/
theorem eval_one_cyclicColAscentPoly (n : ℕ) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cyclicColAscentPoly n) = n.factorial := by
  rw [cyclicColAscentPoly_def, map_sum]
  simp only [map_prod, map_pow, MvPolynomial.eval_X, one_pow, Finset.prod_const_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Int.nsmul_eq_mul,
    mul_one]

/-- Summing `cyclicLatinEulerian n k` over all bounded column-ascent tuples
`k : Fin n → {0, ..., n - 1}` yields `n!`. -/
theorem sum_piFinset_cyclicLatinEulerian (n : ℕ) :
    ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range n),
      cyclicLatinEulerian n k = n.factorial := by
  have heval := eval_one_cyclicColAscentPoly n
  rw [cyclicColAscentPoly_eq_sum_monomial, map_sum] at heval
  simp only [MvPolynomial.eval_monomial, Finsupp.prod, one_pow, Finset.prod_const_one,
    mul_one] at heval
  exact_mod_cast heval

/-- The multivariate directed inventory polynomial `directedInventoryPoly n` is homogeneous of
total degree `n - 1`. -/
theorem isHomogeneous_directedInventoryPoly (n : ℕ) :
    (directedInventoryPoly n).IsHomogeneous (n - 1) := by
  rw [directedInventoryPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ ↦ ?_
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun d : Fin (n - 1) ↦ (MvPolynomial.X d : MvPolynomial (Fin (n - 1)) ℤ) ^
      cyclicDiffProfile π d) (cyclicDiffProfile π)
    fun d _ ↦ MvPolynomial.isHomogeneous_X_pow (R := ℤ) d (cyclicDiffProfile π d)
  rwa [sum_cyclicDiffProfile π] at hp

/-- Scaling homogeneity $\Gamma_n(t y) = t^{n - 1} \Gamma_n(y)$ of `directedInventoryPoly n` in any
commutative ring `R`. -/
theorem aeval_smul_directedInventoryPoly {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (y : Fin (n - 1) → R) :
    MvPolynomial.aeval (fun d ↦ t * y d) (directedInventoryPoly n) =
      t ^ (n - 1) * MvPolynomial.aeval y (directedInventoryPoly n) := by
  rw [directedInventoryPoly_def, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [map_prod, map_prod]; simp_rw [map_pow, MvPolynomial.aeval_X, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_cyclicDiffProfile]

end MassAndHomogeneity

/-! ### Multiplicative unit-group symmetries of the inventory -/

section UnitSymmetry

private lemma unit_mul_succ_val_pos {n : ℕ} (u : (ZMod n)ˣ) (d : Fin (n - 1)) :
    0 < ((u : ZMod n) * ((d.val + 1 : ℕ) : ZMod n)).val := by
  have hd : d.val < n - 1 := d.isLt; have : NeZero n := ⟨by omega⟩
  apply Nat.pos_of_ne_zero; intro h0
  have hx0 : (u : ZMod n) * ((d.val + 1 : ℕ) : ZMod n) = 0 := (ZMod.val_eq_zero _).mp h0
  have hd0 : ((d.val + 1 : ℕ) : ZMod n) = 0 := by
    have hmul := congrArg ((↑u⁻¹ : ZMod n) * ·) hx0
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using hmul
  have hv := ZMod.val_natCast_of_lt (by omega : d.val + 1 < n)
  rw [hd0, ZMod.val_zero] at hv; omega

/-- Permutation of `Fin (n - 1)` induced by a multiplicative unit `u : (ZMod n)ˣ` scaling nonzero
cyclic differences `δ = d.val + 1 ∈ {1, ..., n - 1}` to `[u * δ]_n ∈ {1, ..., n - 1}`. -/
def unitDiffEquiv {n : ℕ} (u : (ZMod n)ˣ) : Equiv.Perm (Fin (n - 1)) where
  toFun d := ⟨((u : ZMod n) * ((d.val + 1 : ℕ) : ZMod n)).val - 1, by
    have hd : d.val < n - 1 := d.isLt; have : NeZero n := ⟨by omega⟩
    have hlt := ZMod.val_lt ((u : ZMod n) * ((d.val + 1 : ℕ) : ZMod n))
    have hne : ((u : ZMod n) * ((d.val + 1 : ℕ) : ZMod n)).val ≠ 0 := fun h0 ↦ by
      have hm := congrArg ((↑u⁻¹ : ZMod n) * ·) ((ZMod.val_eq_zero _).mp h0)
      simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at hm
      have hv := ZMod.val_natCast_of_lt (by omega : d.val + 1 < n)
      rw [hm, ZMod.val_zero] at hv; omega
    omega⟩
  invFun d := ⟨((↑u⁻¹ : ZMod n) * ((d.val + 1 : ℕ) : ZMod n)).val - 1, by
    have hd : d.val < n - 1 := d.isLt; have : NeZero n := ⟨by omega⟩
    have hlt := ZMod.val_lt ((↑u⁻¹ : ZMod n) * ((d.val + 1 : ℕ) : ZMod n))
    have hne : ((↑u⁻¹ : ZMod n) * ((d.val + 1 : ℕ) : ZMod n)).val ≠ 0 := fun h0 ↦ by
      have hm := congrArg ((u : ZMod n) * ·) ((ZMod.val_eq_zero _).mp h0)
      simp only [← mul_assoc, Units.mul_inv, one_mul, mul_zero] at hm
      have hv := ZMod.val_natCast_of_lt (by omega : d.val + 1 < n)
      rw [hm, ZMod.val_zero] at hv; omega
    omega⟩
  left_inv d := by
    have hd : d.val < n - 1 := d.isLt; have : NeZero n := ⟨by omega⟩
    ext; dsimp
    rw [Nat.sub_add_cancel (unit_mul_succ_val_pos u d), ZMod.natCast_zmod_val, ← mul_assoc,
      Units.inv_mul, one_mul, ZMod.val_natCast_of_lt (by omega)]; omega
  right_inv d := by
    have hd : d.val < n - 1 := d.isLt; have : NeZero n := ⟨by omega⟩
    ext; dsimp
    rw [Nat.sub_add_cancel (unit_mul_succ_val_pos u⁻¹ d), ZMod.natCast_zmod_val, ← mul_assoc,
      Units.mul_inv, one_mul, ZMod.val_natCast_of_lt (by omega)]; omega

/-- Underlying natural-number value of `unitDiffEquiv u d`. -/
@[simp, grind =]
lemma unitDiffEquiv_apply_val {n : ℕ} (u : (ZMod n)ˣ) (d : Fin (n - 1)) :
    (unitDiffEquiv u d).val = ((u : ZMod n) * ((d.val + 1 : ℕ) : ZMod n)).val - 1 := by
  rfl

/-- Definitional formula for `unitDiffEquiv`. -/
lemma unitDiffEquiv_def {n : ℕ} (u : (ZMod n)ˣ) (d : Fin (n - 1)) :
    unitDiffEquiv u d =
      ⟨((u : ZMod n) * ((d.val + 1 : ℕ) : ZMod n)).val - 1,
        unitDiffEquiv_apply_val u d ▸ (unitDiffEquiv u d).isLt⟩ := by
  rfl

/-- The inverse of `unitDiffEquiv u` is `unitDiffEquiv u⁻¹`. -/
@[simp]
theorem unitDiffEquiv_symm {n : ℕ} (u : (ZMod n)ˣ) :
    (unitDiffEquiv u).symm = unitDiffEquiv u⁻¹ := by
  rfl

/-- In `ZMod n`, `(unitDiffEquiv u d).val + 1` represents `u * (d.val + 1)`. -/
theorem cast_unitDiffEquiv_succ_zmod {n : ℕ} (u : (ZMod n)ˣ) (d : Fin (n - 1)) :
    (((unitDiffEquiv u d).val + 1 : ℕ) : ZMod n) =
      (u : ZMod n) * ((d.val + 1 : ℕ) : ZMod n) := by
  have hd : d.val < n - 1 := d.isLt; have : NeZero n := ⟨by omega⟩
  rw [unitDiffEquiv_apply_val, Nat.sub_add_cancel (unit_mul_succ_val_pos u d),
    ZMod.natCast_zmod_val]

/-- For `2 ≤ n`, multiplication by `-1 : (ZMod n)ˣ` induces the reversal permutation `Fin.revPerm`
on `Fin (n - 1)`. -/
theorem unitDiffEquiv_neg_one {n : ℕ} (hn : 2 ≤ n) :
    unitDiffEquiv (-1 : (ZMod n)ˣ) = Fin.revPerm := by
  have : NeZero n := ⟨by omega⟩
  ext d
  have hd : d.val < n - 1 := d.isLt
  have hu := (unitDiffEquiv (-1 : (ZMod n)ˣ) d).isLt; have hr := (Fin.revPerm d).isLt
  suffices hsucc : (unitDiffEquiv (-1 : (ZMod n)ˣ) d).val + 1 = (Fin.revPerm d).val + 1 by omega
  apply eq_of_cast_zmod_eq (n := n) (by omega) (by omega)
  rw [cast_unitDiffEquiv_succ_zmod, Units.val_neg, Units.val_one, neg_one_mul]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  rw [show n - 1 - (d.val + 1) + 1 = n - (d.val + 1) by omega, Nat.cast_sub (by omega),
    CharP.cast_eq_zero (ZMod n) n, zero_sub]

private def unitValPerm {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) : Equiv.Perm (Fin n) where
  toFun x := ⟨((u : ZMod n) * (x.val : ZMod n)).val, ZMod.val_lt _⟩
  invFun x := ⟨((↑u⁻¹ : ZMod n) * (x.val : ZMod n)).val, ZMod.val_lt _⟩
  left_inv x := by
    ext; dsimp
    rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.inv_mul, one_mul, ZMod.val_natCast_of_lt x.isLt]
  right_inv x := by
    ext; dsimp
    rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul, ZMod.val_natCast_of_lt x.isLt]

private lemma cyclicDiffProfile_unitValPerm_mul {n : ℕ} [NeZero n] (u : (ZMod n)ˣ)
    (π : Equiv.Perm (Fin n)) (d : Fin (n - 1)) :
    cyclicDiffProfile (unitValPerm u * π) (unitDiffEquiv u d) = cyclicDiffProfile π d := by
  rw [cyclicDiffProfile_def, cyclicDiffProfile_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hj : j.val < n - 1 := j.isLt; have hd : d.val < n - 1 := d.isLt
  have hcd_u : ((cyclicDiff (unitValPerm u * π) j : ℕ) : ZMod n) =
      (u : ZMod n) * ((cyclicDiff π j : ℕ) : ZMod n) := by
    rw [cast_cyclicDiff_zmod, cast_cyclicDiff_zmod]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, unitValPerm, Equiv.coe_fn_mk,
      ZMod.natCast_zmod_val]; ring
  constructor
  · intro hEq
    have hz : ((cyclicDiff (unitValPerm u * π) j : ℕ) : ZMod n) =
        (((unitDiffEquiv u d).val + 1 : ℕ) : ZMod n) := by rw [hEq]
    rw [hcd_u, cast_unitDiffEquiv_succ_zmod] at hz
    have hm := congrArg ((↑u⁻¹ : ZMod n) * ·) hz
    simp only [← mul_assoc, Units.inv_mul, one_mul] at hm
    exact eq_of_cast_zmod_eq (n := n)
      (Nat.lt_of_le_of_lt (cyclicDiff_le_pred π j) (by omega)) (by omega) hm
  · intro hEq
    have hu := (unitDiffEquiv u d).isLt
    apply eq_of_cast_zmod_eq (n := n)
      (Nat.lt_of_le_of_lt (cyclicDiff_le_pred _ j) (by omega)) (by omega)
    rw [hcd_u, cast_unitDiffEquiv_succ_zmod, hEq]

/-- Coefficient symmetry $D_n(m \circ u^{-1}) = D_n(m)$ of `directedInventory n` under any unit
`u : (ZMod n)ˣ`. -/
theorem directedInventory_comp_unitDiffEquiv (n : ℕ) (u : (ZMod n)ˣ) (m : Fin (n - 1) → ℕ) :
    directedInventory n (m ∘ unitDiffEquiv u⁻¹) = directedInventory n m := by
  obtain hn1 | hn2 : n ≤ 1 ∨ 2 ≤ n := by omega
  · rw [show m ∘ unitDiffEquiv u⁻¹ = m by ext d; have := d.isLt; omega]
  · have : NeZero n := ⟨by omega⟩
    rw [directedInventory_def, directedInventory_def]; symm
    refine Finset.card_bij (fun π _ ↦ unitValPerm u * π) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro π hπ
      have hm : cyclicDiffProfile π = m := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; ext d
      conv_lhs => rw [((unitDiffEquiv u).apply_symm_apply d).symm]
      rw [cyclicDiffProfile_unitValPerm_mul, hm]; rfl
    · intro π hπ
      have hm : cyclicDiffProfile π = m ∘ unitDiffEquiv u⁻¹ := (Finset.mem_filter.mp hπ).2
      have hmul : unitValPerm u * (unitValPerm u⁻¹ * π) = π := by
        ext x; dsimp [unitValPerm]
        rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul,
          ZMod.val_natCast_of_lt (π x).isLt]
      refine ⟨unitValPerm u⁻¹ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmul⟩; ext d
      have h1 := cyclicDiffProfile_unitValPerm_mul u (unitValPerm u⁻¹ * π) d
      rw [hmul, hm] at h1
      simpa only [Function.comp_apply, ← unitDiffEquiv_symm, Equiv.symm_apply_apply] using h1.symm

/-- Generating-polynomial symmetry $\Gamma_n(y_{[u]_n}, \dots, y_{[(n - 1)u]_n}) = \Gamma_n(y)$
for every unit `u : (ZMod n)ˣ`. -/
theorem rename_unitDiffEquiv_directedInventoryPoly (n : ℕ) (u : (ZMod n)ˣ) :
    MvPolynomial.rename (unitDiffEquiv u) (directedInventoryPoly n) = directedInventoryPoly n := by
  obtain hn1 | hn2 : n ≤ 1 ∨ 2 ≤ n := by omega
  · rw [show (unitDiffEquiv u : Fin (n - 1) → Fin (n - 1)) = id by ext d; have := d.isLt; omega,
      MvPolynomial.rename_id]; rfl
  · have : NeZero n := ⟨by omega⟩
    rw [directedInventoryPoly_def, map_sum]
    have hterm : ∀ π : Equiv.Perm (Fin n),
        (MvPolynomial.rename (unitDiffEquiv u))
            (∏ d : Fin (n - 1), (MvPolynomial.X d : MvPolynomial (Fin (n - 1)) ℤ) ^
              cyclicDiffProfile π d) =
          ∏ d : Fin (n - 1), (MvPolynomial.X d : MvPolynomial (Fin (n - 1)) ℤ) ^
            cyclicDiffProfile (unitValPerm u * π) d := fun π ↦ by
      rw [map_prod]
      simp_rw [map_pow, MvPolynomial.rename_X, ← cyclicDiffProfile_unitValPerm_mul u π]
      exact Equiv.prod_comp (unitDiffEquiv u)
        (fun d ↦ (MvPolynomial.X d : MvPolynomial (Fin (n - 1)) ℤ) ^
          cyclicDiffProfile (unitValPerm u * π) d)
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.mulLeft (unitValPerm u))
      (fun π ↦ ∏ d : Fin (n - 1), (MvPolynomial.X d : MvPolynomial (Fin (n - 1)) ℤ) ^
        cyclicDiffProfile π d)

/-- Complete variable-reversal symmetry
$\Gamma_n(y_{n - 1}, \dots, y_1) = \Gamma_n(y_1, \dots, y_{n - 1})$. -/
theorem rename_revPerm_directedInventoryPoly (n : ℕ) :
    MvPolynomial.rename Fin.revPerm (directedInventoryPoly n) = directedInventoryPoly n := by
  obtain hn1 | hn2 : n ≤ 1 ∨ 2 ≤ n := by omega
  · rw [show (Fin.revPerm : Fin (n - 1) → Fin (n - 1)) = id by ext d; have := d.isLt; omega,
      MvPolynomial.rename_id]; rfl
  · rw [← unitDiffEquiv_neg_one hn2]
    exact rename_unitDiffEquiv_directedInventoryPoly n (-1 : (ZMod n)ˣ)

end UnitSymmetry

end Papers.arxiv_2609_28808
