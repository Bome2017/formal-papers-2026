module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murdoch J. Gabbay, "Cryptographic
   certificates of validity for trustworthy AI", arXiv:2606.23768,
   https://arxiv.org/abs/2606.23768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23768.Syntax

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Nonnegativity, Soundness, and Completeness (`arXiv:2606.23768`, Section 2)

This module proves the core semantic theorems of Section 2 of Murdoch J. Gabbay,
*Cryptographic certificates of validity for trustworthy AI* (`arXiv:2606.23768`):
nonnegativity of predicate denotations (`Lemma 2.8`, `lemm.geq.0`), soundness and completeness
of the polynomial semantics with respect to the logical connectives (`Theorem 2.9`,
`thrm.basic.obs`), the zero-true / positive-false duality (`Remark 3.2`,
`rmrk.semantic.meaning`, `Figure 3`), and soundness/completeness for range checks
(`Notation 2.4`, `nttn.abbrv`).

## Main results

* `Papers.arxiv_2606_23768.evalPred_nonneg`: `0 ≤ ⟦φ⟧_ς(x)` for every `x ∈ ℚ`
  (`Lemma 2.8`, `lemm.geq.0`).
* `Papers.arxiv_2606_23768.validAt_eq_iff`, `validAt_and_iff`, `validAt_or_iff`,
  `validAt_forallMat_iff`, `validAt_ltMat_iff`, `validAt_matLt_iff`, and `basic_obs`:
  soundness and completeness of the polynomial semantics (`Theorem 2.9`, `thrm.basic.obs`).
* `Papers.arxiv_2606_23768.not_validAt_iff_pos`: invalidity corresponds to strict positivity
  (`Figure 3`, `Remark 3.2`, `rmrk.semantic.meaning`).
* `Papers.arxiv_2606_23768.validClosed_rangeCheck_one_len_iff`: exact integer-range
  characterization of `1 ≤ C_i ≤ len(C)`.
-/

public section

namespace Papers.arxiv_2606_23768

open Polynomial

universe u

/-! ### Nonnegativity (`Lemma 2.8`, `lemm.geq.0`) -/

/-- For every interpretation `ς`, predicate `φ`, and rational evaluation point `x ∈ ℚ`,
`⟦φ⟧_ς(x) ≥ 0` (Lemma `lemm.geq.0`). -/
theorem evalPred_nonneg {σ : Signature.{u}} (ς : Interp σ) :
    ∀ (φ : Pred σ) (x : ℚ), 0 ≤ (evalPred ς φ).eval x
  | .eq t₁ t₂, x => by
    simp only [evalPred_eq, Polynomial.eval_pow, Polynomial.eval_sub]
    exact sq_nonneg _
  | .and φ₁ φ₂, x => by
    simp only [evalPred_and, Polynomial.eval_add]
    exact add_nonneg (evalPred_nonneg ς φ₁ x) (evalPred_nonneg ς φ₂ x)
  | .or φ₁ φ₂, x => by
    simp only [evalPred_or, Polynomial.eval_mul]
    exact mul_nonneg (evalPred_nonneg ς φ₁ x) (evalPred_nonneg ς φ₂ x)
  | .forallMat c φ, x => by
    simp only [evalPred_forallMat, Polynomial.eval_C]
    exact Finset.sum_nonneg fun y _ ↦ evalPred_nonneg ς φ (y : ℚ)
  | .matLt c i t, x => by
    simp only [evalPred_matLt]
    split_ifs <;> simp
  | .ltMat t c i, x => by
    simp only [evalPred_ltMat]
    split_ifs <;> simp

/-- Specialization of Lemma `lemm.geq.0` to integer evaluation points `x ∈ ℤ`. -/
theorem evalPred_nonneg_int {σ : Signature.{u}} (ς : Interp σ) (φ : Pred σ) (x : ℤ) :
    0 ≤ (evalPred ς φ).eval (x : ℚ) :=
  evalPred_nonneg ς φ (x : ℚ)

/-- A predicate is invalid at `x ∈ ℤ` iff its polynomial denotation is strictly positive at `x`
(Remark `rmrk.semantic.meaning`, Figure `fig.zero-true-positive-false`). -/
theorem not_validAt_iff_pos {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) (φ : Pred σ) :
    ¬ ValidAt ς x φ ↔ 0 < (evalPred ς φ).eval (x : ℚ) := by
  have hge := evalPred_nonneg_int ς φ x
  rw [validAt_iff]
  constructor
  · intro hne
    exact lt_of_le_of_ne hge (Ne.symm hne)
  · intro hpos heq
    linarith

/-- A closed predicate is invalid iff its polynomial denotation is strictly positive at `0`
(Remark `rmrk.semantic.meaning`, Figure `fig.zero-true-positive-false`). -/
theorem not_validClosed_iff_pos {σ : Signature.{u}} (ς : Interp σ) (φ : Pred σ) :
    ¬ ValidClosed ς φ ↔ 0 < (evalPred ς φ).eval 0 := by
  simpa [validClosed_iff_validAt_zero] using not_validAt_iff_pos ς 0 φ

/-! ### Soundness and completeness (`Theorem 2.9`, `thrm.basic.obs`) -/

/-- Item 1 of Theorem `thrm.basic.obs`: `x ⊨_ς t = t'` iff `⟦t⟧_ς(x) = ⟦t'⟧_ς(x)`. -/
theorem validAt_eq_iff {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) (t₁ t₂ : Term σ) :
    ValidAt ς x (.eq t₁ t₂) ↔ (evalTerm ς t₁).eval (x : ℚ) = (evalTerm ς t₂).eval (x : ℚ) := by
  rw [validAt_iff, evalPred_eq, Polynomial.eval_pow, Polynomial.eval_sub]
  constructor
  · intro h
    have hsub : (evalTerm ς t₁).eval (x : ℚ) - (evalTerm ς t₂).eval (x : ℚ) = 0 :=
      sq_eq_zero_iff.mp h
    exact sub_eq_zero.mp hsub
  · intro h
    simp [h]

/-- Item 2a of Theorem `thrm.basic.obs`: `x ⊨_ς φ ∧ φ'` iff `x ⊨_ς φ ∧ x ⊨_ς φ'`. -/
theorem validAt_and_iff {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) (φ₁ φ₂ : Pred σ) :
    ValidAt ς x (.and φ₁ φ₂) ↔ ValidAt ς x φ₁ ∧ ValidAt ς x φ₂ := by
  rw [validAt_iff, validAt_iff, validAt_iff, evalPred_and, Polynomial.eval_add]
  exact add_eq_zero_iff_of_nonneg (evalPred_nonneg_int ς φ₁ x) (evalPred_nonneg_int ς φ₂ x)

/-- Item 2b of Theorem `thrm.basic.obs`: `x ⊨_ς φ ∨ φ'` iff `x ⊨_ς φ ∨ x ⊨_ς φ'`. -/
theorem validAt_or_iff {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) (φ₁ φ₂ : Pred σ) :
    ValidAt ς x (.or φ₁ φ₂) ↔ ValidAt ς x φ₁ ∨ ValidAt ς x φ₂ := by
  rw [validAt_iff, validAt_iff, validAt_iff, evalPred_or, Polynomial.eval_mul]
  exact mul_eq_zero

/-- Item 3 of Theorem `thrm.basic.obs`: `x ⊨_ς ∀_C X. φ` iff `x' ⊨_ς φ` for every
`x' ∈ [len(ς(C))]`. -/
theorem validAt_forallMat_iff {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) (c : σ.Sym)
    (φ : Pred σ) :
    ValidAt ς x (.forallMat c φ) ↔ ∀ y ∈ rangeSet (ς c).len, ValidAt ς (y : ℤ) φ := by
  rw [validAt_iff, evalPred_forallMat, Polynomial.eval_C]
  rw [Finset.sum_eq_zero_iff_of_nonneg (f := fun y : ℕ ↦ (evalPred ς φ).eval (y : ℚ))
    (fun y _ ↦ evalPred_nonneg ς φ (y : ℚ))]
  constructor
  · intro h y hy
    rw [validAt_iff]
    simpa using h y hy
  · intro h y hy
    have hy' := h y hy
    rw [validAt_iff] at hy'
    simpa using hy'

/-- `Fin`-indexed form of Item 3 of Theorem `thrm.basic.obs`. -/
theorem validAt_forallMat_iff_fin {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) (c : σ.Sym)
    (φ : Pred σ) :
    ValidAt ς x (.forallMat c φ) ↔
      ∀ j : Fin (ς c).len, ValidAt ς ((j.val + 1 : ℕ) : ℤ) φ := by
  rw [validAt_forallMat_iff]
  constructor
  · intro h j
    exact h (j.val + 1) (mem_rangeSet.mpr ⟨by omega, by omega⟩)
  · intro h y hy
    have hmem := mem_rangeSet.mp hy
    have hj := h ⟨y - 1, by omega⟩
    have hyEq : y - 1 + 1 = y := by omega
    simpa [hyEq] using hj

/-- Item 4a of Theorem `thrm.basic.obs` (`Fin`-indexed): `x ⊨_ς t < C_i` iff
`⟦t⟧_ς(j) < ς(C)_{i, j}` for every column `j`. -/
theorem validAt_ltMat_iff {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) (t : Term σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) :
    ValidAt ς x (.ltMat t c i) ↔
      ∀ j : Fin (ς c).len,
        (evalTerm ς t).eval ((j.val + 1 : ℕ) : ℚ) < ((ς c).entries i j : ℚ) := by
  rw [validAt_iff, evalPred_ltMat]
  split_ifs with h
  · simp only [Polynomial.eval_zero, true_iff]
    exact h
  · simp only [Polynomial.eval_one, one_ne_zero, false_iff]
    exact h

/-- Item 4b of Theorem `thrm.basic.obs` (`Fin`-indexed): `x ⊨_ς C_i < t` iff
`ς(C)_{i, j} < ⟦t⟧_ς(j)` for every column `j`. -/
theorem validAt_matLt_iff {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) (c : σ.Sym)
    (i : Fin (σ.arity c)) (t : Term σ) :
    ValidAt ς x (.matLt c i t) ↔
      ∀ j : Fin (ς c).len,
        ((ς c).entries i j : ℚ) < (evalTerm ς t).eval ((j.val + 1 : ℕ) : ℚ) := by
  rw [validAt_iff, evalPred_matLt]
  split_ifs with h
  · simp only [Polynomial.eval_zero, true_iff]
    exact h
  · simp only [Polynomial.eval_one, one_ne_zero, false_iff]
    exact h

/-- Item 4a of Theorem `thrm.basic.obs` over `rangeSet (ς c).len`. -/
theorem validAt_ltMat_iff_rangeSet {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) (t : Term σ)
    (c : σ.Sym) (i : Fin (σ.arity c)) :
    ValidAt ς x (.ltMat t c i) ↔
      ∀ j (hj : j ∈ rangeSet (ς c).len),
        (evalTerm ς t).eval (j : ℚ) <
          ((ς c).entries i ⟨j - 1, by have h := mem_rangeSet.mp hj; omega⟩ : ℚ) := by
  rw [validAt_ltMat_iff]
  constructor
  · intro h j hj
    have hmem := mem_rangeSet.mp hj
    have hval := h ⟨j - 1, by omega⟩
    have hjEq : j - 1 + 1 = j := by omega
    simpa [hjEq] using hval
  · intro h j
    have hj := h (j.val + 1) (mem_rangeSet.mpr ⟨by omega, by omega⟩)
    simpa using hj

/-- Item 4b of Theorem `thrm.basic.obs` over `rangeSet (ς c).len`. -/
theorem validAt_matLt_iff_rangeSet {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) (c : σ.Sym)
    (i : Fin (σ.arity c)) (t : Term σ) :
    ValidAt ς x (.matLt c i t) ↔
      ∀ j (hj : j ∈ rangeSet (ς c).len),
        ((ς c).entries i ⟨j - 1, by have h := mem_rangeSet.mp hj; omega⟩ : ℚ) <
          (evalTerm ς t).eval (j : ℚ) := by
  rw [validAt_matLt_iff]
  constructor
  · intro h j hj
    have hmem := mem_rangeSet.mp hj
    have hval := h ⟨j - 1, by omega⟩
    have hjEq : j - 1 + 1 = j := by omega
    simpa [hjEq] using hval
  · intro h j
    have hj := h (j.val + 1) (mem_rangeSet.mpr ⟨by omega, by omega⟩)
    simpa using hj

/-- Combined statement of Theorem `thrm.basic.obs` (soundness and completeness of the polynomial
semantics for equality, conjunction, disjunction, bounded universal quantification, and range
checks). -/
theorem basic_obs {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) :
    (∀ t₁ t₂ : Term σ,
      ValidAt ς x (.eq t₁ t₂) ↔
        (evalTerm ς t₁).eval (x : ℚ) = (evalTerm ς t₂).eval (x : ℚ)) ∧
    (∀ φ₁ φ₂ : Pred σ,
      (ValidAt ς x (.and φ₁ φ₂) ↔ ValidAt ς x φ₁ ∧ ValidAt ς x φ₂) ∧
      (ValidAt ς x (.or φ₁ φ₂) ↔ ValidAt ς x φ₁ ∨ ValidAt ς x φ₂)) ∧
    (∀ (c : σ.Sym) (φ : Pred σ),
      ValidAt ς x (.forallMat c φ) ↔ ∀ y ∈ rangeSet (ς c).len, ValidAt ς (y : ℤ) φ) ∧
    (∀ (t : Term σ) (c : σ.Sym) (i : Fin (σ.arity c)),
      (ValidAt ς x (.ltMat t c i) ↔
        ∀ j (hj : j ∈ rangeSet (ς c).len),
          (evalTerm ς t).eval (j : ℚ) <
            ((ς c).entries i ⟨j - 1, by have h := mem_rangeSet.mp hj; omega⟩ : ℚ)) ∧
      (ValidAt ς x (.matLt c i t) ↔
        ∀ j (hj : j ∈ rangeSet (ς c).len),
          ((ς c).entries i ⟨j - 1, by have h := mem_rangeSet.mp hj; omega⟩ : ℚ) <
            (evalTerm ς t).eval (j : ℚ))) :=
  ⟨fun t₁ t₂ ↦ validAt_eq_iff ς x t₁ t₂,
   fun φ₁ φ₂ ↦ ⟨validAt_and_iff ς x φ₁ φ₂, validAt_or_iff ς x φ₁ φ₂⟩,
   fun c φ ↦ validAt_forallMat_iff ς x c φ,
   fun t c i ↦ ⟨validAt_ltMat_iff_rangeSet ς x t c i, validAt_matLt_iff_rangeSet ς x c i t⟩⟩

/-! ### Closed-judgement and range-check corollaries -/

/-- Closed validity of conjunction. -/
theorem validClosed_and_iff {σ : Signature.{u}} (ς : Interp σ) (φ₁ φ₂ : Pred σ) :
    ValidClosed ς (.and φ₁ φ₂) ↔ ValidClosed ς φ₁ ∧ ValidClosed ς φ₂ := by
  simpa [validClosed_iff_validAt_zero] using validAt_and_iff ς 0 φ₁ φ₂

/-- Closed validity of disjunction. -/
theorem validClosed_or_iff {σ : Signature.{u}} (ς : Interp σ) (φ₁ φ₂ : Pred σ) :
    ValidClosed ς (.or φ₁ φ₂) ↔ ValidClosed ς φ₁ ∨ ValidClosed ς φ₂ := by
  simpa [validClosed_iff_validAt_zero] using validAt_or_iff ς 0 φ₁ φ₂

/-- Closed validity of bounded universal quantification over `rangeSet`. -/
theorem validClosed_forallMat_iff {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym) (φ : Pred σ) :
    ValidClosed ς (.forallMat c φ) ↔ ∀ y ∈ rangeSet (ς c).len, ValidAt ς (y : ℤ) φ := by
  simpa [validClosed_iff_validAt_zero] using validAt_forallMat_iff ς 0 c φ

/-- Closed validity of bounded universal quantification (`Fin`-indexed). -/
theorem validClosed_forallMat_iff_fin {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym) (φ : Pred σ) :
    ValidClosed ς (.forallMat c φ) ↔
      ∀ j : Fin (ς c).len, ValidAt ς ((j.val + 1 : ℕ) : ℤ) φ := by
  simpa [validClosed_iff_validAt_zero] using validAt_forallMat_iff_fin ς 0 c φ

/-- Closed validity of lower range-checks `t < C_i`. -/
theorem validClosed_ltMat_iff {σ : Signature.{u}} (ς : Interp σ) (t : Term σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) :
    ValidClosed ς (.ltMat t c i) ↔
      ∀ j : Fin (ς c).len,
        (evalTerm ς t).eval ((j.val + 1 : ℕ) : ℚ) < ((ς c).entries i j : ℚ) := by
  simpa [validClosed_iff_validAt_zero] using validAt_ltMat_iff ς 0 t c i

/-- Closed validity of upper range-checks `C_i < t`. -/
theorem validClosed_matLt_iff {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) (t : Term σ) :
    ValidClosed ς (.matLt c i t) ↔
      ∀ j : Fin (ς c).len,
        ((ς c).entries i j : ℚ) < (evalTerm ς t).eval ((j.val + 1 : ℕ) : ℚ) := by
  simpa [validClosed_iff_validAt_zero] using validAt_matLt_iff ς 0 c i t

/-- General validity characterization of the two-sided range-check `t₁ ≤ C_i ≤ t₂`
(Notation `nttn.abbrv`). -/
theorem validClosed_rangeCheck_iff {σ : Signature.{u}} (ς : Interp σ) (t₁ : Term σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) (t₂ : Term σ) :
    ValidClosed ς (Pred.rangeCheck t₁ c i t₂) ↔
      ∀ j : Fin (ς c).len,
        (evalTerm ς t₁).eval ((j.val + 1 : ℕ) : ℚ) - 1 < ((ς c).entries i j : ℚ) ∧
        ((ς c).entries i j : ℚ) < (evalTerm ς t₂).eval ((j.val + 1 : ℕ) : ℚ) + 1 := by
  have heq : ValidClosed ς (Pred.rangeCheck t₁ c i t₂) ↔
      ValidClosed ς (.and (.ltMat (.add t₁ (.const (-1))) c i)
        (.matLt c i (.add t₂ (.const 1)))) := by
    simp only [validClosed_iff, evalPred_rangeCheck, evalPred_and]
  rw [heq, validClosed_and_iff, validClosed_ltMat_iff, validClosed_matLt_iff]
  simp only [evalTerm_add, evalTerm_const, Polynomial.eval_add, Polynomial.eval_C,
    Int.cast_neg, Int.cast_one]
  constructor
  · rintro ⟨h₁, h₂⟩ j
    exact ⟨by linarith [h₁ j], by linarith [h₂ j]⟩
  · intro h
    exact ⟨fun j ↦ by linarith [(h j).1], fun j ↦ by linarith [(h j).2]⟩

/-- For integer-valued boundary terms `1` and `len(C)`, the two-sided range-check
`1 ≤ C_i ≤ len(C)` holds iff every entry in row `i` satisfies `1 ≤ C_{i, j} ≤ len(C)`. -/
theorem validClosed_rangeCheck_one_len_iff {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) :
    ValidClosed ς (Pred.rangeCheck (.const 1) c i (.len c)) ↔
      ∀ j : Fin (ς c).len, 1 ≤ (ς c).entries i j ∧ (ς c).entries i j ≤ ((ς c).len : ℤ) := by
  rw [validClosed_rangeCheck_iff]
  simp only [evalTerm_const, evalTerm_len, Polynomial.eval_C, Int.cast_one]
  refine forall_congr' fun j ↦ ?_
  have h1 : (0 : ℚ) < ((ς c).entries i j : ℚ) ↔ (1 : ℤ) ≤ (ς c).entries i j := by
    have hq : ((0 : ℤ) : ℚ) < ((ς c).entries i j : ℚ) ↔ (0 : ℤ) < (ς c).entries i j :=
      Int.cast_lt
    simp only [Int.cast_zero] at hq
    rw [hq]
    omega
  have h2 : ((ς c).entries i j : ℚ) < ((ς c).len : ℚ) + 1 ↔
      (ς c).entries i j ≤ ((ς c).len : ℤ) := by
    have hq : ((ς c).entries i j : ℚ) < ((((ς c).len : ℤ) + 1 : ℤ) : ℚ) ↔
        (ς c).entries i j < ((ς c).len : ℤ) + 1 := Int.cast_lt
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at hq
    rw [hq]
    omega
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨h1.mp (by linarith), h2.mp hu⟩
  · rintro ⟨hl, hu⟩
    exact ⟨by linarith [h1.mpr hl], h2.mpr hu⟩

end Papers.arxiv_2606_23768
