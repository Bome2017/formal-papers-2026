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

public import Papers.arxiv_2606_23768.Soundness

import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Examples and Recursive Exponentiation Specification (`arXiv:2606.23768`, Section 3)

This module formalizes all examples, definitions, lemmas, and remarks of Section 3 of
Murdoch J. Gabbay, *Cryptographic certificates of validity for trustworthy AI*
(`arXiv:2606.23768`):

* Section 3.1 (`Example 3.1`, `xmpl.simplest.example.semantics`): syntactic truth/falsehood
  (`0 = 0`, `0 = 1`) and the three one-line validity predicates `χ_m` (negation), `χ_a`
  (addition), and `χ_p` (strict positivity), together with their exact polynomial denotations
  and matrix-entry characterizations.
* Section 3.2 (`Definitions 3.3, 3.5, 3.6`, `Figure 4`, `Lemma 3.7`, `Examples 3.8, 3.9`,
  `Remarks 3.4, 3.11`): the inductive definition of `pow(a, b)`, partial power matrices
  (`EncodesPartialPow`), the polynomial certificate specification `χ_pow`, soundness
  (`validClosed_chiPow_imp_encodesPartialPow`, `lemm.pow.poly.spec`), all four valid witness
  matrices (`xmpl.pow.do`), both counterexample matrices disproving the converse (`xmpl.pow`),
  the repaired witness matrix, and the binary exponentiation recurrences (`rmrk.pow.mitigate`).

## Main definitions

* `Papers.arxiv_2606_23768.chiNeg`, `chiAdd`, `chiPos`: the one-line validity predicates
  `χ_m`, `χ_a`, `χ_p` (`Example 3.1`).
* `Papers.arxiv_2606_23768.PowRel`: the inductively defined exponentiation relation
  (`Definition 3.3`, `Remark 3.4`).
* `Papers.arxiv_2606_23768.EncodesPartialPow`: predicate stating that a `4 × ln` integer
  matrix encodes a partial power function (`Definition 3.5`, `defn.matrix.encodes.pow`).
* `Papers.arxiv_2606_23768.powBC`, `powIS`, `chiPow`: the base-case, inductive-step, and
  certificate predicates for exponentiation (`Definition 3.6`, `Figure 4`, `fig.pow.poly`).

## Main results

* `Papers.arxiv_2606_23768.validClosed_chiNeg_iff`, `validClosed_chiAdd_iff`,
  `validClosed_chiPos_iff`: exact characterizations of `χ_m`, `χ_a`, `χ_p` (`Example 3.1`).
* `Papers.arxiv_2606_23768.validClosed_chiPow_imp_encodesPartialPow`: if `⊨_ς χ_pow` then
  `ς(pow)` encodes a partial power function (`Lemma 3.7`, `lemm.pow.poly.spec`).
* `Papers.arxiv_2606_23768.not_converse_pow_poly_spec`: the converse of Lemma 3.7 fails,
  witnessed by both matrices in `Example 3.9` (`xmpl.pow`).
-/

public section

namespace Papers.arxiv_2606_23768

open Polynomial

universe u

/-! ### Section 3.1: Truth, falsehood, and three one-line examples -/

/-- `0 = 0` is valid under every interpretation (Example `xmpl.simplest.example.semantics`). -/
theorem validClosed_truePred {σ : Signature.{u}} (ς : Interp σ) :
    ValidClosed ς .truePred := by
  simp [validClosed_iff]

/-- `0 = 1` is invalid under every interpretation (Example `xmpl.simplest.example.semantics`). -/
theorem not_validClosed_falsePred {σ : Signature.{u}} (ς : Interp σ) :
    ¬ ValidClosed ς .falsePred := by
  simp [validClosed_iff]

/-- Validity predicate `χ_m = ∀_m X. (m₂(X) = (-1) * m₁(X))` for an arity-2 symbol `m`
(Example `xmpl.simplest.example.semantics`). -/
def chiNeg {σ : Signature.{u}} (m : σ.Sym) (hm : σ.arity m = 2) : Pred σ :=
  .forallMat m (.eq (.app m ⟨1, by omega⟩ .var) (.mul (.const (-1)) (.app m ⟨0, by omega⟩ .var)))

/-- `chiNeg` is closed. -/
theorem chiNeg_isClosed {σ : Signature.{u}} (m : σ.Sym) (hm : σ.arity m = 2) :
    (chiNeg m hm).isClosed = true := by
  simp [chiNeg]

/-- Explicit polynomial denotation of `χ_m` (Example `xmpl.simplest.example.semantics`). -/
theorem evalPred_chiNeg {σ : Signature.{u}} (ς : Interp σ) (m : σ.Sym) (hm : σ.arity m = 2) :
    evalPred ς (chiNeg m hm) =
      Polynomial.C (∑ x ∈ rangeSet (ς m).len,
        ((interpolant ((ς m).row ⟨1, by omega⟩)).eval (x : ℚ) -
          (-1) * (interpolant ((ς m).row ⟨0, by omega⟩)).eval (x : ℚ)) ^ 2) := by
  simp [chiNeg]

/-- `⊨_ς χ_m` holds iff in every column of `ς(m)`, row 2 is the negation of row 1
(Example `xmpl.simplest.example.semantics`). -/
theorem validClosed_chiNeg_iff {σ : Signature.{u}} (ς : Interp σ) (m : σ.Sym)
    (hm : σ.arity m = 2) :
    ValidClosed ς (chiNeg m hm) ↔
      ∀ j : Fin (ς m).len, (ς m).entries ⟨1, by omega⟩ j = - (ς m).entries ⟨0, by omega⟩ j := by
  rw [chiNeg, validClosed_forallMat_iff_fin]
  refine forall_congr' fun j ↦ ?_
  rw [validAt_eq_iff]
  simp only [evalTerm_mul, evalTerm_const, Polynomial.eval_mul, Polynomial.eval_C,
    Int.cast_natCast, eval_evalTerm_app_var, Int.cast_neg, Int.cast_one, neg_one_mul]
  exact_mod_cast Iff.rfl

/-- Validity predicate `χ_a = ∀_a X. (a₃(X) = a₁(X) + a₂(X))` for an arity-3 symbol `a`
(Example `xmpl.simplest.example.semantics`). -/
def chiAdd {σ : Signature.{u}} (a : σ.Sym) (ha : σ.arity a = 3) : Pred σ :=
  .forallMat a (.eq (.app a ⟨2, by omega⟩ .var)
    (.add (.app a ⟨0, by omega⟩ .var) (.app a ⟨1, by omega⟩ .var)))

/-- `chiAdd` is closed. -/
theorem chiAdd_isClosed {σ : Signature.{u}} (a : σ.Sym) (ha : σ.arity a = 3) :
    (chiAdd a ha).isClosed = true := by
  simp [chiAdd]

/-- Explicit polynomial denotation of `χ_a` (Example `xmpl.simplest.example.semantics`). -/
theorem evalPred_chiAdd {σ : Signature.{u}} (ς : Interp σ) (a : σ.Sym) (ha : σ.arity a = 3) :
    evalPred ς (chiAdd a ha) =
      Polynomial.C (∑ x ∈ rangeSet (ς a).len,
        ((interpolant ((ς a).row ⟨2, by omega⟩)).eval (x : ℚ) -
          ((interpolant ((ς a).row ⟨0, by omega⟩)).eval (x : ℚ) +
            (interpolant ((ς a).row ⟨1, by omega⟩)).eval (x : ℚ))) ^ 2) := by
  simp [chiAdd]

/-- `⊨_ς χ_a` holds iff in every column of `ς(a)`, row 3 equals the sum of rows 1 and 2
(Example `xmpl.simplest.example.semantics`). -/
theorem validClosed_chiAdd_iff {σ : Signature.{u}} (ς : Interp σ) (a : σ.Sym)
    (ha : σ.arity a = 3) :
    ValidClosed ς (chiAdd a ha) ↔
      ∀ j : Fin (ς a).len,
        (ς a).entries ⟨2, by omega⟩ j =
          (ς a).entries ⟨0, by omega⟩ j + (ς a).entries ⟨1, by omega⟩ j := by
  rw [chiAdd, validClosed_forallMat_iff_fin]
  refine forall_congr' fun j ↦ ?_
  rw [validAt_eq_iff]
  simp only [evalTerm_add, Polynomial.eval_add, Int.cast_natCast, eval_evalTerm_app_var]
  exact_mod_cast Iff.rfl

/-- Validity predicate `χ_p = (0 < p₁)` for an arity-1 symbol `p`
(Example `xmpl.simplest.example.semantics`). -/
def chiPos {σ : Signature.{u}} (p : σ.Sym) (hp : σ.arity p = 1) : Pred σ :=
  .ltMat (.const 0) p ⟨0, by omega⟩

/-- `chiPos` is closed. -/
theorem chiPos_isClosed {σ : Signature.{u}} (p : σ.Sym) (hp : σ.arity p = 1) :
    (chiPos p hp).isClosed = true := by
  simp [chiPos]

/-- Explicit polynomial denotation of `χ_p` (Example `xmpl.simplest.example.semantics`). -/
theorem evalPred_chiPos {σ : Signature.{u}} (ς : Interp σ) (p : σ.Sym) (hp : σ.arity p = 1) :
    evalPred ς (chiPos p hp) =
      if ∀ j : Fin (ς p).len, 0 < (ς p).entries ⟨0, by omega⟩ j then 0 else 1 := by
  simp only [chiPos, evalPred_ltMat, evalTerm_const, Polynomial.eval_C, Int.cast_zero]
  have hiff :
      (∀ j : Fin (ς p).len, (0 : ℚ) < ((ς p).entries ⟨0, by omega⟩ j : ℚ)) ↔
        ∀ j : Fin (ς p).len, (0 : ℤ) < (ς p).entries ⟨0, by omega⟩ j := by
    refine forall_congr' fun j ↦ ?_
    exact_mod_cast Iff.rfl
  by_cases h : ∀ j : Fin (ς p).len, (0 : ℤ) < (ς p).entries ⟨0, by omega⟩ j
  · simp [h, hiff.mpr h]
  · have hq : ¬ ∀ j : Fin (ς p).len, (0 : ℚ) < ((ς p).entries ⟨0, by omega⟩ j : ℚ) :=
      mt hiff.mp h
    simp only [h, hq, ↓reduceIte]

/-- `⊨_ς χ_p` holds iff every entry in the single row of `ς(p)` is strictly positive
(Example `xmpl.simplest.example.semantics`). -/
theorem validClosed_chiPos_iff {σ : Signature.{u}} (ς : Interp σ) (p : σ.Sym)
    (hp : σ.arity p = 1) :
    ValidClosed ς (chiPos p hp) ↔
      ∀ j : Fin (ς p).len, 0 < (ς p).entries ⟨0, by omega⟩ j := by
  rw [chiPos, validClosed_ltMat_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [evalTerm_const, Polynomial.eval_C, Int.cast_zero]
  exact_mod_cast Iff.rfl

/-! ### Section 3.2: Inductive exponentiation and partial power matrices -/

/-- Inductively defined exponentiation relation `pow(a, b) = c` generated by the base case
`pow(a, 0) = 1` and inductive step `pow(a, b + 1) = a * pow(a, b)`
(Definition `defn.pow.clauses`, Remark `rmrk.derivation-tree`). -/
inductive PowRel : ℤ → ℕ → ℤ → Prop
  /-- Base case `(BC)`: `pow(a, 0) = 1`. -/
  | base (a : ℤ) : PowRel a 0 1
  /-- Inductive step `(IS)`: if `pow(a, b) = c` then `pow(a, b + 1) = a * c`. -/
  | step {a : ℤ} {b : ℕ} {c : ℤ} : PowRel a b c → PowRel a (b + 1) (a * c)

/-- `PowRel a b c` holds iff `c = a ^ b` (Definition `defn.pow.clauses`). -/
theorem powRel_iff {a c : ℤ} {b : ℕ} : PowRel a b c ↔ c = a ^ b := by
  constructor
  · intro h
    induction h with
    | base => simp
    | step _ ih =>
      rw [ih, pow_succ']
  · intro h
    subst h
    induction b with
    | zero => simpa using PowRel.base a
    | succ b ih =>
      rw [pow_succ']
      exact PowRel.step ih

/-- Explicit derivation tree for `pow(2, 2) = 4` (Remark `rmrk.derivation-tree`). -/
theorem powRel_two_two : PowRel 2 2 4 :=
  PowRel.step (PowRel.step (PowRel.base 2))

/-- Binary exponentiation derived rule for even exponents: `pow(a, b) = c → pow(a, 2 * b) = c * c`
(Remark `rmrk.pow.mitigate`). -/
theorem powRel_two_mul {a c : ℤ} {b : ℕ} (h : PowRel a b c) :
    PowRel a (2 * b) (c * c) := by
  rw [powRel_iff] at h ⊢
  rw [h, two_mul, pow_add]

/-- Binary exponentiation derived rule for odd exponents:
`pow(a, b) = c → pow(a, 2 * b + 1) = a * c * c` (Remark `rmrk.pow.mitigate`). -/
theorem powRel_two_mul_add_one {a c : ℤ} {b : ℕ} (h : PowRel a b c) :
    PowRel a (2 * b + 1) (a * c * c) := by
  rw [powRel_iff] at h ⊢
  rw [h, pow_succ', two_mul, pow_add, mul_assoc]

/-- A `4 × ln` integer matrix `C` encodes a partial power function when in every column `j`,
entry 2 is a nonnegative integer `b` and entry 3 equals `C_{1, j} ^ b`
(Definition `defn.matrix.encodes.pow`). -/
def EncodesPartialPow {ln : ℕ} (C : Matrix (Fin 4) (Fin ln) ℤ) : Prop :=
  ∀ j : Fin ln, ∃ b : ℕ, C 1 j = (b : ℤ) ∧ C 2 j = (C 0 j) ^ b

/-- Equivalent `Int.toNat` characterization of `EncodesPartialPow` with explicit nonnegativity
guard `0 ≤ C 1 j`. -/
theorem encodesPartialPow_iff_nonneg {ln : ℕ} (C : Matrix (Fin 4) (Fin ln) ℤ) :
    EncodesPartialPow C ↔ ∀ j : Fin ln, 0 ≤ C 1 j ∧ C 2 j = (C 0 j) ^ (C 1 j).toNat := by
  refine forall_congr' fun j ↦ ?_
  constructor
  · rintro ⟨b, hb, hpow⟩
    refine ⟨by omega, ?_⟩
    rw [hb, Int.toNat_natCast]
    exact hpow
  · rintro ⟨hnonneg, hpow⟩
    exact ⟨(C 1 j).toNat, (Int.toNat_of_nonneg hnonneg).symm, hpow⟩

/-- Every matrix satisfying `EncodesPartialPow` also satisfies the rational integer-power
identity `(C 2 j : ℚ) = (C 0 j : ℚ) ^ (C 1 j)` in every column. -/
theorem encodesPartialPow_zpow {ln : ℕ} {C : Matrix (Fin 4) (Fin ln) ℤ}
    (hC : EncodesPartialPow C) (j : Fin ln) :
    (C 2 j : ℚ) = (C 0 j : ℚ) ^ (C 1 j) := by
  rcases hC j with ⟨b, hb, hpow⟩
  rw [hb, hpow, zpow_natCast]
  push_cast
  rfl

/-! ### Polynomial specification `χ_pow` (`Definition 3.6`, `Figure 4`) and `Lemma 3.7` -/

/-- Row 1 (`in₁(t)`) of the arity-4 symbol `c` (Figure `fig.pow.poly`). -/
def powIn1 {σ : Signature.{u}} (c : σ.Sym) (hc : σ.arity c = 4) (t : Term σ) : Term σ :=
  .app c ⟨0, by omega⟩ t

/-- Row 2 (`in₂(t)`) of the arity-4 symbol `c` (Figure `fig.pow.poly`). -/
def powIn2 {σ : Signature.{u}} (c : σ.Sym) (hc : σ.arity c = 4) (t : Term σ) : Term σ :=
  .app c ⟨1, by omega⟩ t

/-- Row 3 (`out(t)`) of the arity-4 symbol `c` (Figure `fig.pow.poly`). -/
def powOut {σ : Signature.{u}} (c : σ.Sym) (hc : σ.arity c = 4) (t : Term σ) : Term σ :=
  .app c ⟨2, by omega⟩ t

/-- Row 4 (`rec(t)`) of the arity-4 symbol `c` (Figure `fig.pow.poly`). -/
def powRec {σ : Signature.{u}} (c : σ.Sym) (hc : σ.arity c = 4) (t : Term σ) : Term σ :=
  .app c ⟨3, by omega⟩ t

/-- Base-case clause `BC(X) = (in₂(X) = 0) ∧ (out(X) = 1)` (Figure `fig.pow.poly`). -/
def powBC {σ : Signature.{u}} (c : σ.Sym) (hc : σ.arity c = 4) : Pred σ :=
  .and (.eq (powIn2 c hc .var) (.const 0)) (.eq (powOut c hc .var) (.const 1))

/-- Inductive-step clause `IS(X)` from Figure `fig.pow.poly`:
`in₁(X) = in₁(rec(X)) ∧ in₂(X) = in₂(rec(X)) + 1 ∧ out(X) = in₁(X) * out(rec(X))`. -/
def powIS {σ : Signature.{u}} (c : σ.Sym) (hc : σ.arity c = 4) : Pred σ :=
  .and
    (.and
      (.eq (powIn1 c hc .var) (powIn1 c hc (powRec c hc .var)))
      (.eq (powIn2 c hc .var) (.add (powIn2 c hc (powRec c hc .var)) (.const 1))))
    (.eq (powOut c hc .var) (.mul (powIn1 c hc .var) (powOut c hc (powRec c hc .var))))

/-- Validity certificate predicate `χ_pow` for partial exponentiation matrices
(Definition `defn.pow.poly.spec`, Figure `fig.pow.poly`):
`(1 ≤ rec ≤ len(pow)) ∧ ∀_pow X. (BC(X) ∨ IS(X))`. -/
def chiPow {σ : Signature.{u}} (c : σ.Sym) (hc : σ.arity c = 4) : Pred σ :=
  .and (Pred.rangeCheck (.const 1) c ⟨3, by omega⟩ (.len c))
    (.forallMat c (.or (powBC c hc) (powIS c hc)))

/-- `chiPow` is closed. -/
theorem chiPow_isClosed {σ : Signature.{u}} (c : σ.Sym) (hc : σ.arity c = 4) :
    (chiPow c hc).isClosed = true := by
  simp [chiPow]

/-- Helper evaluating a row of `c` composed with `rec(X)` at column `j` when row 4 points to
column `k`. -/
private theorem eval_app_powRec_of_eq {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym)
    (hc : σ.arity c = 4) (r : Fin (σ.arity c)) (j k : Fin (ς c).len)
    (hjk : ((k.val + 1 : ℕ) : ℤ) = (ς c).entries ⟨3, by omega⟩ j) :
    (evalTerm ς (.app c r (powRec c hc .var))).eval ((j.val + 1 : ℕ) : ℚ) =
      ((ς c).entries r k : ℚ) := by
  rw [eval_evalTerm_app]
  have hrec : (evalTerm ς (powRec c hc .var)).eval ((j.val + 1 : ℕ) : ℚ) =
      ((k.val + 1 : ℕ) : ℚ) := by
    rw [powRec, eval_evalTerm_app_var]
    exact_mod_cast hjk.symm
  rw [hrec]
  simpa [IntMatrix.row_apply] using interpolant_eval (ς c).len ((ς c).row r) k

/-- Exact entrywise characterization of `⊨_ς χ_pow` (combining Theorem `thrm.basic.obs` with
Figure `fig.pow.poly`). -/
theorem validClosed_chiPow_iff {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym)
    (hc : σ.arity c = 4) :
    ValidClosed ς (chiPow c hc) ↔
      (∀ j : Fin (ς c).len,
        1 ≤ ((ς c).reindexRows hc).entries 3 j ∧
          ((ς c).reindexRows hc).entries 3 j ≤ ((ς c).len : ℤ)) ∧
      (∀ j : Fin (ς c).len,
        (((ς c).reindexRows hc).entries 1 j = 0 ∧ ((ς c).reindexRows hc).entries 2 j = 1) ∨
        (∃ k : Fin (ς c).len,
          ((k.val + 1 : ℕ) : ℤ) = ((ς c).reindexRows hc).entries 3 j ∧
          ((ς c).reindexRows hc).entries 0 j = ((ς c).reindexRows hc).entries 0 k ∧
          ((ς c).reindexRows hc).entries 1 j = ((ς c).reindexRows hc).entries 1 k + 1 ∧
          ((ς c).reindexRows hc).entries 2 j =
            ((ς c).reindexRows hc).entries 0 j * ((ς c).reindexRows hc).entries 2 k)) := by
  rw [chiPow, validClosed_and_iff, validClosed_rangeCheck_one_len_iff,
    validClosed_forallMat_iff_fin]
  have hM3 : ∀ j : Fin (ς c).len,
      ((ς c).reindexRows hc).entries 3 j = (ς c).entries ⟨3, by omega⟩ j := fun j ↦ rfl
  constructor
  · rintro ⟨hrange, hall⟩
    have hrange' : ∀ j : Fin (ς c).len,
        1 ≤ ((ς c).reindexRows hc).entries 3 j ∧
          ((ς c).reindexRows hc).entries 3 j ≤ ((ς c).len : ℤ) :=
      fun j ↦ by simpa only [hM3] using hrange j
    refine ⟨hrange', fun j ↦ ?_⟩
    have hj := (validAt_or_iff ς ((j.val + 1 : ℕ) : ℤ) (powBC c hc) (powIS c hc)).mp (hall j)
    rcases hj with hbc | his
    · left
      rw [powBC, validAt_and_iff, validAt_eq_iff, validAt_eq_iff] at hbc
      simp only [powIn2, powOut, evalTerm_const, Polynomial.eval_C, Int.cast_natCast,
        eval_evalTerm_app_var, Int.cast_zero, Int.cast_one] at hbc
      have h1 : (ς c).entries ⟨1, by omega⟩ j = 0 := by exact_mod_cast hbc.1
      have h2 : (ς c).entries ⟨2, by omega⟩ j = 1 := by exact_mod_cast hbc.2
      exact ⟨h1, h2⟩
    · right
      have hbounds := hrange j
      let k : Fin (ς c).len := ⟨((ς c).entries ⟨3, by omega⟩ j).toNat - 1, by omega⟩
      have hjk : ((k.val + 1 : ℕ) : ℤ) = (ς c).entries ⟨3, by omega⟩ j := by
        dsimp [k]
        omega
      rw [powIS, validAt_and_iff, validAt_and_iff, validAt_eq_iff, validAt_eq_iff,
        validAt_eq_iff] at his
      rcases his with ⟨⟨heq1, heq2⟩, heq3⟩
      simp only [powIn1, powIn2, powOut, evalTerm_add, evalTerm_mul, evalTerm_const,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Int.cast_natCast,
        eval_evalTerm_app_var, Int.cast_one] at heq1 heq2 heq3
      rw [eval_app_powRec_of_eq ς c hc ⟨0, by omega⟩ j k hjk] at heq1
      rw [eval_app_powRec_of_eq ς c hc ⟨1, by omega⟩ j k hjk] at heq2
      rw [eval_app_powRec_of_eq ς c hc ⟨2, by omega⟩ j k hjk] at heq3
      refine ⟨k, hjk, ?_, ?_, ?_⟩
      · exact_mod_cast heq1
      · exact_mod_cast heq2
      · exact_mod_cast heq3
  · rintro ⟨hrange, hall⟩
    refine ⟨fun j ↦ by simpa only [hM3] using hrange j, fun j ↦ ?_⟩
    rw [validAt_or_iff]
    rcases hall j with ⟨h1, h2⟩ | ⟨k, hjk, heq1, heq2, heq3⟩
    · left
      rw [powBC, validAt_and_iff, validAt_eq_iff, validAt_eq_iff]
      simp only [powIn2, powOut, evalTerm_const, Polynomial.eval_C, Int.cast_natCast,
        eval_evalTerm_app_var, Int.cast_zero, Int.cast_one]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · right
      rw [powIS, validAt_and_iff, validAt_and_iff, validAt_eq_iff, validAt_eq_iff,
        validAt_eq_iff]
      simp only [powIn1, powIn2, powOut, evalTerm_add, evalTerm_mul, evalTerm_const,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Int.cast_natCast,
        eval_evalTerm_app_var, Int.cast_one]
      rw [eval_app_powRec_of_eq ς c hc ⟨0, by omega⟩ j k hjk]
      rw [eval_app_powRec_of_eq ς c hc ⟨1, by omega⟩ j k hjk]
      rw [eval_app_powRec_of_eq ς c hc ⟨2, by omega⟩ j k hjk]
      exact ⟨⟨by exact_mod_cast heq1, by exact_mod_cast heq2⟩, by exact_mod_cast heq3⟩

/-- **Lemma `lemm.pow.poly.spec` (Lemma 3.7)**: If `⊨_ς χ_pow` then `ς(pow)` encodes a
partial power function (for every column `j`, `C_{2, j} ≥ 0` and `C_{3, j} = C_{1, j}^{C_{2, j}}`).
-/
theorem validClosed_chiPow_imp_encodesPartialPow {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym)
    (hc : σ.arity c = 4) (hvalid : ValidClosed ς (chiPow c hc)) :
    EncodesPartialPow ((ς c).reindexRows hc).entries := by
  have hchar := (validClosed_chiPow_iff ς c hc).mp hvalid
  rcases hchar with ⟨_, hstep⟩
  -- Step 1: Every column has nonnegative exponent (via a column minimizing row 2).
  have hnonneg : ∀ j : Fin (ς c).len, 0 ≤ ((ς c).reindexRows hc).entries 1 j := by
    intro j
    have hne : (Finset.univ : Finset (Fin (ς c).len)).Nonempty := ⟨j, Finset.mem_univ j⟩
    obtain ⟨j₀, _, hj₀min⟩ :=
      Finset.exists_min_image Finset.univ (fun i ↦ ((ς c).reindexRows hc).entries 1 i) hne
    have hj₀ : ((ς c).reindexRows hc).entries 1 j₀ = 0 := by
      rcases hstep j₀ with ⟨h1, _⟩ | ⟨k, _, _, heq2, _⟩
      · exact h1
      · have hle : ((ς c).reindexRows hc).entries 1 j₀ ≤ ((ς c).reindexRows hc).entries 1 k :=
          hj₀min k (Finset.mem_univ k)
        omega
    have hle : ((ς c).reindexRows hc).entries 1 j₀ ≤ ((ς c).reindexRows hc).entries 1 j :=
      hj₀min j (Finset.mem_univ j)
    omega
  -- Step 2: Induct on `n : ℕ` to show row 3 equals `(row 1) ^ n` whenever row 2 equals `n`.
  have hpow : ∀ (n : ℕ) (j : Fin (ς c).len),
      ((ς c).reindexRows hc).entries 1 j = (n : ℤ) →
        ((ς c).reindexRows hc).entries 2 j = (((ς c).reindexRows hc).entries 0 j) ^ n := by
    intro n
    induction n with
    | zero =>
      intro j hj
      rcases hstep j with ⟨_, h2⟩ | ⟨k, _, _, heq2, _⟩
      · simpa using h2
      · have hk := hnonneg k
        omega
    | succ n ih =>
      intro j hj
      rcases hstep j with ⟨h1, _⟩ | ⟨k, _, heq1, heq2, heq3⟩
      · omega
      · have hk1 : ((ς c).reindexRows hc).entries 1 k = (n : ℤ) := by omega
        have hk2 : ((ς c).reindexRows hc).entries 2 k =
            (((ς c).reindexRows hc).entries 0 k) ^ n := ih k hk1
        rw [heq3, hk2, ← heq1, pow_succ']
  intro j
  refine ⟨(((ς c).reindexRows hc).entries 1 j).toNat, ?_, ?_⟩
  · exact (Int.toNat_of_nonneg (hnonneg j)).symm
  · exact hpow (((ς c).reindexRows hc).entries 1 j).toNat j
      (Int.toNat_of_nonneg (hnonneg j)).symm

/-! ### Concrete witnesses (`Example 3.8`, `xmpl.pow.do`) and counterexamples (`Example 3.9`) -/

/-- A minimal 1-symbol signature with a single arity-4 symbol `pow`. -/
abbrev powSignature : Signature.{0} :=
  ⟨Unit, fun _ ↦ 4, fun _ ↦ by decide⟩

/-- Interpret the single symbol of `powSignature` by a `4 × ln` integer matrix. -/
abbrev powInterp {ln : ℕ} (M : Matrix (Fin 4) (Fin ln) ℤ) : Interp powSignature :=
  fun _ ↦ ⟨ln, M⟩

/-- The specification predicate `χ_pow` in `powSignature`. -/
def chiPowStd : Pred powSignature :=
  chiPow () rfl

/-- First valid matrix in Example `xmpl.pow.do`: columns `(2,0,1,1)`, `(2,1,2,1)`, `(2,2,4,2)`. -/
def powMatrix1 : Matrix (Fin 4) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, _ => 2
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 2
    | 2, 0 => 1
    | 2, 1 => 2
    | 2, 2 => 4
    | 3, 0 => 1
    | 3, 1 => 1
    | 3, 2 => 2

/-- Second valid matrix in Example `xmpl.pow.do` (reversed column order). -/
def powMatrix2 : Matrix (Fin 4) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, _ => 2
    | 1, 0 => 2
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => 4
    | 2, 1 => 2
    | 2, 2 => 1
    | 3, 0 => 2
    | 3, 1 => 3
    | 3, 2 => 3

/-- Third valid matrix in Example `xmpl.pow.do` (duplicated base-case columns). -/
def powMatrix3 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, _ => 2
    | 1, 0 => 0
    | 1, 1 => 2
    | 1, 2 => 1
    | 1, 3 => 0
    | 2, 0 => 1
    | 2, 1 => 4
    | 2, 2 => 2
    | 2, 3 => 1
    | 3, 0 => 2
    | 3, 1 => 3
    | 3, 2 => 1
    | 3, 3 => 1

/-- Fourth valid matrix in Example `xmpl.pow.do` (computing `2^1 = 2` and `3^1 = 3`). -/
def powMatrix4 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3
    | 0, 1 => 2
    | 0, 2 => 3
    | 0, 3 => 2
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => 1
    | 1, 3 => 1
    | 2, 0 => 1
    | 2, 1 => 1
    | 2, 2 => 3
    | 2, 3 => 2
    | 3, 0 => 1
    | 3, 1 => 1
    | 3, 2 => 1
    | 3, 3 => 2

/-- Example `xmpl.pow.do` (matrix 1): `powMatrix1` satisfies `⊨_ς χ_pow`. -/
theorem powMatrix1_valid : ValidClosed (powInterp powMatrix1) chiPowStd := by
  rw [chiPowStd, validClosed_chiPow_iff]
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro j
    fin_cases j
    · left; decide
    · right; exact ⟨0, by decide⟩
    · right; exact ⟨1, by decide⟩

/-- Example `xmpl.pow.do` (matrix 2): `powMatrix2` satisfies `⊨_ς χ_pow`. -/
theorem powMatrix2_valid : ValidClosed (powInterp powMatrix2) chiPowStd := by
  rw [chiPowStd, validClosed_chiPow_iff]
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro j
    fin_cases j
    · right; exact ⟨1, by decide⟩
    · right; exact ⟨2, by decide⟩
    · left; decide

/-- Example `xmpl.pow.do` (matrix 3): `powMatrix3` satisfies `⊨_ς χ_pow`. -/
theorem powMatrix3_valid : ValidClosed (powInterp powMatrix3) chiPowStd := by
  rw [chiPowStd, validClosed_chiPow_iff]
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro j
    fin_cases j
    · left; decide
    · right; exact ⟨2, by decide⟩
    · right; exact ⟨0, by decide⟩
    · left; decide

/-- Example `xmpl.pow.do` (matrix 4): `powMatrix4` satisfies `⊨_ς χ_pow`. -/
theorem powMatrix4_valid : ValidClosed (powInterp powMatrix4) chiPowStd := by
  rw [chiPowStd, validClosed_chiPow_iff]
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro j
    fin_cases j
    · left; decide
    · left; decide
    · right; exact ⟨0, by decide⟩
    · right; exact ⟨1, by decide⟩

/-- First failure matrix in Example `xmpl.pow`: the single column `(2, 2, 4, 2)^T` encodes
`2^2 = 4` but has an out-of-range recursive pointer `2 > 1`. -/
def powFailMatrix1 : Matrix (Fin 4) (Fin 1) ℤ :=
  Matrix.of fun i _ ↦
    match i with
    | 0 => 2
    | 1 => 2
    | 2 => 4
    | 3 => 2

/-- Second failure matrix in Example `xmpl.pow`: encodes `2^2 = 4, 2^1 = 2, 2^0 = 1`,
but the unused pointer in column 3 is `0 ∉ {1, 2, 3}`. -/
def powFailMatrix2 : Matrix (Fin 4) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, _ => 2
    | 1, 0 => 2
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => 4
    | 2, 1 => 2
    | 2, 2 => 1
    | 3, 0 => 2
    | 3, 1 => 3
    | 3, 2 => 0

/-- Repaired version of `powFailMatrix2` replacing the underlined `0` by `1`
(Example `xmpl.pow`). -/
def powFailMatrix2Repaired : Matrix (Fin 4) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, _ => 2
    | 1, 0 => 2
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => 4
    | 2, 1 => 2
    | 2, 2 => 1
    | 3, 0 => 2
    | 3, 1 => 3
    | 3, 2 => 1

/-- Example `xmpl.pow` (matrix 1): `powFailMatrix1` encodes a partial power function yet
fails `χ_pow`. -/
theorem powFailMatrix1_encodes_and_not_valid :
    EncodesPartialPow powFailMatrix1 ∧ ¬ ValidClosed (powInterp powFailMatrix1) chiPowStd := by
  constructor
  · intro j
    fin_cases j
    exact ⟨2, by decide⟩
  · intro h
    have hrange := ((validClosed_chiPow_iff (powInterp powFailMatrix1) () rfl).mp h).1 0
    have hle : (2 : ℤ) ≤ 1 := hrange.2
    omega

/-- Example `xmpl.pow` (matrix 2): `powFailMatrix2` encodes a partial power function yet
fails `χ_pow`. -/
theorem powFailMatrix2_encodes_and_not_valid :
    EncodesPartialPow powFailMatrix2 ∧ ¬ ValidClosed (powInterp powFailMatrix2) chiPowStd := by
  constructor
  · intro j
    fin_cases j
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · intro h
    have hrange := ((validClosed_chiPow_iff (powInterp powFailMatrix2) () rfl).mp h).1 2
    have hge : (1 : ℤ) ≤ 0 := hrange.1
    omega

/-- Example `xmpl.pow`: replacing `0` with `1` in `powFailMatrix2` repairs the certificate. -/
theorem powFailMatrix2Repaired_valid :
    ValidClosed (powInterp powFailMatrix2Repaired) chiPowStd := by
  rw [chiPowStd, validClosed_chiPow_iff]
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro j
    fin_cases j
    · right; exact ⟨1, by decide⟩
    · right; exact ⟨2, by decide⟩
    · left; decide

/-- The converse of Lemma `lemm.pow.poly.spec` does not hold (Example `xmpl.pow`). -/
theorem not_converse_pow_poly_spec :
    ∃ (ln : ℕ) (M : Matrix (Fin 4) (Fin ln) ℤ),
      1 ≤ ln ∧ EncodesPartialPow M ∧ ¬ ValidClosed (powInterp M) chiPowStd :=
  ⟨1, powFailMatrix1, le_rfl, powFailMatrix1_encodes_and_not_valid⟩

/-! ### Joint non-vacuity witness across all Section 3 specifications -/

/-- Four-symbol signature combining the Section 3 symbols `m : 2`, `a : 3`, `p : 1`, and
`pow : 4`. -/
inductive DemoSym : Type
  /-- Negation symbol `m : 2`. -/
  | neg
  /-- Addition symbol `a : 3`. -/
  | add
  /-- Strict-positivity symbol `p : 1`. -/
  | pos
  /-- Exponentiation symbol `pow : 4`. -/
  | pow
  deriving DecidableEq

/-- Signature assigning arities `2, 3, 1, 4` to `DemoSym`. -/
abbrev demoSignature : Signature.{0} :=
  ⟨DemoSym,
    fun s ↦ match s with
      | .neg => 2
      | .add => 3
      | .pos => 1
      | .pow => 4,
    fun s ↦ match s with
      | .neg => by decide
      | .add => by decide
      | .pos => by decide
      | .pow => by decide⟩

/-- Concrete non-degenerate interpretation of `demoSignature` with multi-column matrices for
all four symbols. -/
def demoInterp : Interp demoSignature
  | .neg => ⟨2, Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 3
      | 0, 1 => -5
      | 1, 0 => -3
      | 1, 1 => 5⟩
  | .add => ⟨2, Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2
      | 0, 1 => -4
      | 1, 0 => 7
      | 1, 1 => 10
      | 2, 0 => 9
      | 2, 1 => 6⟩
  | .pos => ⟨3, Matrix.of fun _ j ↦
      match j with
      | 0 => 3
      | 1 => 7
      | 2 => 11⟩
  | .pow => ⟨3, powMatrix1⟩

/-- Joint non-vacuity witness: `demoInterp` simultaneously validates `χ_m`, `χ_a`, `χ_p`, and
`χ_pow`, and its `pow` interpretation encodes a partial power function. -/
theorem demoInterp_joint_witness :
    ValidClosed demoInterp (chiNeg DemoSym.neg rfl) ∧
    ValidClosed demoInterp (chiAdd DemoSym.add rfl) ∧
    ValidClosed demoInterp (chiPos DemoSym.pos rfl) ∧
    ValidClosed demoInterp (chiPow DemoSym.pow rfl) ∧
    EncodesPartialPow ((demoInterp DemoSym.pow).reindexRows rfl).entries := by
  have hneg : ValidClosed demoInterp (chiNeg DemoSym.neg rfl) := by
    rw [validClosed_chiNeg_iff]
    intro j
    fin_cases j <;> decide
  have hadd : ValidClosed demoInterp (chiAdd DemoSym.add rfl) := by
    rw [validClosed_chiAdd_iff]
    intro j
    fin_cases j <;> decide
  have hpos : ValidClosed demoInterp (chiPos DemoSym.pos rfl) := by
    rw [validClosed_chiPos_iff]
    intro j
    fin_cases j <;> decide
  have hpow : ValidClosed demoInterp (chiPow DemoSym.pow rfl) := by
    rw [validClosed_chiPow_iff]
    refine ⟨?_, ?_⟩
    · intro j
      fin_cases j <;> decide
    · intro j
      fin_cases j
      · left; decide
      · right; exact ⟨⟨0, by decide⟩, by decide⟩
      · right; exact ⟨⟨1, by decide⟩, by decide⟩
  exact ⟨hneg, hadd, hpos, hpow,
    validClosed_chiPow_imp_encodesPartialPow demoInterp DemoSym.pow rfl hpow⟩

end Papers.arxiv_2606_23768
