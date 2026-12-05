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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial Syntax, Interpolation, and Semantics (`arXiv:2606.23768`, Section 2)

This module formalizes the syntax of terms and predicates, integer matrices, Lagrange
interpolation on `{1, …, ln}`, polynomial semantics in `ℚ[X]`, and validity judgements
from Section 2 of Murdoch J. Gabbay, *Cryptographic certificates of validity for trustworthy AI*
(`arXiv:2606.23768`, Definitions `defn.logical.syntax`, `defn.interpolation`, and
`defn.the.denotation`, Notations `nttn.PQ`, `nttn.abbrv`, and `nttn.matrix.nttn`, and
Figures `fig.syntax` and `fig.polynomial.semantics`).

## Main definitions

* `Papers.arxiv_2606_23768.rangeSet`: the 1-based index set `[n] = {1, …, n} ⊆ ℕ`.
* `Papers.arxiv_2606_23768.Signature`: a signature of polynomial function symbols with
  positive arities (`Definition 2.3`, `defn.logical.syntax`).
* `Papers.arxiv_2606_23768.Term` and `Papers.arxiv_2606_23768.Pred`: mutually inductive
  syntax of terms and predicates (`Figure 1`, `fig.syntax`).
* `Papers.arxiv_2606_23768.IntMatrix`: an integer matrix with fixed row count `ar` and
  variable column count `len` (`Notation 2.5`, `nttn.matrix.nttn`).
* `Papers.arxiv_2606_23768.interpolant`: the unique rational polynomial interpolant of an
  integer tuple on `(1, 2, …, ln)` via `Lagrange.interpolate` (`Definition 2.6`,
  `defn.interpolation`).
* `Papers.arxiv_2606_23768.Interp`, `evalTerm`, `evalPred`, `ValidAt`, `ValidClosed`:
  interpretations, polynomial semantics in `ℚ[X]`, and validity judgements (`Definition 2.7`,
  `defn.the.denotation`, `Figure 2`, `fig.polynomial.semantics`).

## Main results

* `Papers.arxiv_2606_23768.existsUnique_interpolant`: existence and uniqueness of the
  interpolating polynomial of degree `< ln` (`Definition 2.6`, `defn.interpolation`).
* `Papers.arxiv_2606_23768.evalPred_closed_eval_eq`: closed predicates denote constant
  polynomials, so `ValidClosed` is independent of the evaluation point (`Footnote 2`).
-/

public section

namespace Papers.arxiv_2606_23768

open Polynomial

universe u

/-! ### Index sets and signatures -/

/-- The 1-based finite index set `[n] = {1, …, n} ⊆ ℕ` (Section 2, Notation 2.1). -/
def rangeSet (n : ℕ) : Finset ℕ := Finset.Icc 1 n

/-- Membership in `rangeSet n` is equivalent to `1 ≤ x ∧ x ≤ n`. -/
@[simp]
theorem mem_rangeSet {n x : ℕ} : x ∈ rangeSet n ↔ 1 ≤ x ∧ x ≤ n := by
  simp [rangeSet]

/-- The cardinality of `rangeSet n` is `n`. -/
@[simp]
theorem card_rangeSet (n : ℕ) : (rangeSet n).card = n := by
  simp [rangeSet]

/-- Summing a function over `rangeSet n` equals summing over `Fin n` shifted by `+ 1`. -/
theorem sum_rangeSet_eq_sum_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ x ∈ rangeSet n, f x = ∑ j : Fin n, f (j.val + 1) := by
  refine Finset.sum_bij (fun x hx ↦ ⟨x - 1, by
      have h := mem_rangeSet.mp hx
      omega⟩) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ h
    have h₁ := mem_rangeSet.mp hx₁
    have h₂ := mem_rangeSet.mp hx₂
    have hval : x₁ - 1 = x₂ - 1 := congrArg Fin.val h
    omega
  · intro j _
    refine ⟨j.val + 1, mem_rangeSet.mpr ⟨by omega, by omega⟩, ?_⟩
    apply Fin.ext
    dsimp only
    omega
  · intro x hx
    have h := mem_rangeSet.mp hx
    congr 1
    dsimp only
    omega

/-- A signature of polynomial function symbols `C ∈ PolyFunc`, each carrying a fixed arity
`arity C ≥ 1` (Definition `defn.logical.syntax`). -/
structure Signature where
  /-- The type of polynomial function symbols `PolyFunc`. -/
  Sym : Type u
  /-- The fixed arity of each polynomial function symbol. -/
  arity : Sym → ℕ
  /-- Every polynomial function symbol has arity at least `1`. -/
  arity_pos : ∀ c : Sym, 0 < arity c

/-! ### Mutually inductive syntax of terms and predicates -/

mutual

/-- Terms `t` of the polynomial logic over signature `σ` (Definition `defn.logical.syntax`,
Figure `fig.syntax`). -/
inductive Term (σ : Signature.{u}) : Type u
  /-- The distinguished index variable symbol `X`. -/
  | var : Term σ
  /-- An integer constant `a ∈ ℤ`. -/
  | const (a : ℤ) : Term σ
  /-- Term addition `t₁ + t₂`. -/
  | add (t₁ t₂ : Term σ) : Term σ
  /-- Term multiplication `t₁ * t₂`. -/
  | mul (t₁ t₂ : Term σ) : Term σ
  /-- Application `C_i(t)` of the `i`-th row of polynomial function symbol `C`,
  where `i : Fin (σ.arity c)` encodes `i ∈ [arity(C)]`. -/
  | app (c : σ.Sym) (i : Fin (σ.arity c)) (t : Term σ) : Term σ
  /-- The column-length term `len(C)`. -/
  | len (c : σ.Sym) : Term σ
  /-- Reification `reify(φ)` viewing a predicate as a term. -/
  | reify (φ : Pred σ) : Term σ

/-- Predicates `φ, ψ` of the polynomial logic over signature `σ` (Definition `defn.logical.syntax`,
Figure `fig.syntax`). -/
inductive Pred (σ : Signature.{u}) : Type u
  /-- Term equality `t₁ = t₂`. -/
  | eq (t₁ t₂ : Term σ) : Pred σ
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : Pred σ) : Pred σ
  /-- Disjunction `φ₁ ∨ φ₂`. -/
  | or (φ₁ φ₂ : Pred σ) : Pred σ
  /-- Bounded universal quantification `∀_C X. φ` over the columns of `C`. -/
  | forallMat (c : σ.Sym) (φ : Pred σ) : Pred σ
  /-- Upper range-check `C_i < t` across all columns of `C`. -/
  | matLt (c : σ.Sym) (i : Fin (σ.arity c)) (t : Term σ) : Pred σ
  /-- Lower range-check `t < C_i` across all columns of `C`. -/
  | ltMat (t : Term σ) (c : σ.Sym) (i : Fin (σ.arity c)) : Pred σ

end

/-- Two-sided range-check abbreviation `t₁ ≤ C_i ≤ t₂` defined as
`(t₁ - 1 < C_i) ∧ (C_i < t₂ + 1)` (Notation `nttn.abbrv`). -/
def Pred.rangeCheck {σ : Signature.{u}} (t₁ : Term σ) (c : σ.Sym) (i : Fin (σ.arity c))
    (t₂ : Term σ) : Pred σ :=
  .and (.ltMat (.add t₁ (.const (-1))) c i) (.matLt c i (.add t₂ (.const 1)))

/-- Syntactic truth `0 = 0` (Example `xmpl.simplest.example.semantics`). -/
def Pred.truePred {σ : Signature.{u}} : Pred σ :=
  .eq (.const 0) (.const 0)

/-- Syntactic falsehood `0 = 1` (Example `xmpl.simplest.example.semantics`). -/
def Pred.falsePred {σ : Signature.{u}} : Pred σ :=
  .eq (.const 0) (.const 1)

mutual

/-- Boolean closedness predicate for terms: `true` iff the index variable `X` does not occur
free in `t` (Definition `defn.the.denotation`, item 3). -/
def Term.isClosed {σ : Signature.{u}} : Term σ → Bool
  | .var => false
  | .const _ => true
  | .add t₁ t₂ => t₁.isClosed && t₂.isClosed
  | .mul t₁ t₂ => t₁.isClosed && t₂.isClosed
  | .app _ _ t => t.isClosed
  | .len _ => true
  | .reify φ => φ.isClosed

/-- Boolean closedness predicate for predicates: `true` iff `X` does not occur free in `φ`.
Universal quantifiers `∀_C X. φ` and range-checks `C_i < t`, `t < C_i` bind `X` over
`[len(ς(C))]` (Definition `defn.the.denotation`, item 3, and Figure `fig.polynomial.semantics`). -/
def Pred.isClosed {σ : Signature.{u}} : Pred σ → Bool
  | .eq t₁ t₂ => t₁.isClosed && t₂.isClosed
  | .and φ₁ φ₂ => φ₁.isClosed && φ₂.isClosed
  | .or φ₁ φ₂ => φ₁.isClosed && φ₂.isClosed
  | .forallMat _ _ => true
  | .matLt _ _ _ => true
  | .ltMat _ _ _ => true

end

/-- Closedness of `Term.var`. -/
@[simp] theorem Term.isClosed_var {σ : Signature.{u}} :
    (Term.var : Term σ).isClosed = false := by rfl

/-- Closedness of `Term.const`. -/
@[simp] theorem Term.isClosed_const {σ : Signature.{u}} (a : ℤ) :
    (Term.const (σ := σ) a).isClosed = true := by rfl

/-- Closedness of `Term.add`. -/
@[simp] theorem Term.isClosed_add {σ : Signature.{u}} (t₁ t₂ : Term σ) :
    (Term.add t₁ t₂).isClosed = (t₁.isClosed && t₂.isClosed) := by rfl

/-- Closedness of `Term.mul`. -/
@[simp] theorem Term.isClosed_mul {σ : Signature.{u}} (t₁ t₂ : Term σ) :
    (Term.mul t₁ t₂).isClosed = (t₁.isClosed && t₂.isClosed) := by rfl

/-- Closedness of `Term.app`. -/
@[simp] theorem Term.isClosed_app {σ : Signature.{u}} (c : σ.Sym) (i : Fin (σ.arity c))
    (t : Term σ) : (Term.app c i t).isClosed = t.isClosed := by rfl

/-- Closedness of `Term.len`. -/
@[simp] theorem Term.isClosed_len {σ : Signature.{u}} (c : σ.Sym) :
    (Term.len c).isClosed = true := by rfl

/-- Closedness of `Term.reify`. -/
@[simp] theorem Term.isClosed_reify {σ : Signature.{u}} (φ : Pred σ) :
    (Term.reify φ).isClosed = φ.isClosed := by rfl

/-- Closedness of `Pred.eq`. -/
@[simp] theorem Pred.isClosed_eq {σ : Signature.{u}} (t₁ t₂ : Term σ) :
    (Pred.eq t₁ t₂).isClosed = (t₁.isClosed && t₂.isClosed) := by rfl

/-- Closedness of `Pred.and`. -/
@[simp] theorem Pred.isClosed_and {σ : Signature.{u}} (φ₁ φ₂ : Pred σ) :
    (Pred.and φ₁ φ₂).isClosed = (φ₁.isClosed && φ₂.isClosed) := by rfl

/-- Closedness of `Pred.or`. -/
@[simp] theorem Pred.isClosed_or {σ : Signature.{u}} (φ₁ φ₂ : Pred σ) :
    (Pred.or φ₁ φ₂).isClosed = (φ₁.isClosed && φ₂.isClosed) := by rfl

/-- Closedness of `Pred.forallMat`. -/
@[simp] theorem Pred.isClosed_forallMat {σ : Signature.{u}} (c : σ.Sym) (φ : Pred σ) :
    (Pred.forallMat c φ).isClosed = true := by rfl

/-- Closedness of `Pred.matLt`. -/
@[simp] theorem Pred.isClosed_matLt {σ : Signature.{u}} (c : σ.Sym) (i : Fin (σ.arity c))
    (t : Term σ) : (Pred.matLt c i t).isClosed = true := by rfl

/-- Closedness of `Pred.ltMat`. -/
@[simp] theorem Pred.isClosed_ltMat {σ : Signature.{u}} (t : Term σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) : (Pred.ltMat t c i).isClosed = true := by rfl

/-- Closedness of `Pred.rangeCheck`. -/
@[simp] theorem Pred.isClosed_rangeCheck {σ : Signature.{u}} (t₁ : Term σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) (t₂ : Term σ) : (Pred.rangeCheck t₁ c i t₂).isClosed = true := by rfl

/-- Closedness of `Pred.truePred`. -/
@[simp] theorem Pred.isClosed_truePred {σ : Signature.{u}} :
    (Pred.truePred (σ := σ)).isClosed = true := by rfl

/-- Closedness of `Pred.falsePred`. -/
@[simp] theorem Pred.isClosed_falsePred {σ : Signature.{u}} :
    (Pred.falsePred (σ := σ)).isClosed = true := by rfl

/-! ### Integer matrices and Lagrange interpolation -/

/-- An integer matrix with fixed row count `ar` and arbitrary column length `len`
(Notation `nttn.matrix.nttn`). -/
structure IntMatrix (ar : ℕ) where
  /-- The number of columns `len(C)`. -/
  len : ℕ
  /-- The `ar × len` integer matrix entries `C_{i, j}`. -/
  entries : Matrix (Fin ar) (Fin len) ℤ

/-- The `i`-th row `C_i` of an integer matrix `C` as a vector of length `C.len`
(Notation `nttn.matrix.nttn`). -/
def IntMatrix.row {ar : ℕ} (C : IntMatrix ar) (i : Fin ar) : Fin C.len → ℤ :=
  fun j ↦ C.entries i j

/-- Evaluating the `i`-th row at column `j` yields `C.entries i j`. -/
@[simp]
theorem IntMatrix.row_apply {ar : ℕ} (C : IntMatrix ar) (i : Fin ar) (j : Fin C.len) :
    C.row i j = C.entries i j := by rfl

/-- Reindex the rows of an `IntMatrix` along an equality of row counts `h : ar = ar'`. -/
@[expose]
def IntMatrix.reindexRows {ar ar' : ℕ} (h : ar = ar') (C : IntMatrix ar) : IntMatrix ar' where
  len := C.len
  entries := Matrix.of fun i j ↦ C.entries (i.cast h.symm) j

/-- Reindexing rows preserves the column length. -/
@[simp]
theorem IntMatrix.reindexRows_len {ar ar' : ℕ} (h : ar = ar') (C : IntMatrix ar) :
    (C.reindexRows h).len = C.len := by rfl

/-- Entry lookup on a row-reindexed matrix. -/
@[simp]
theorem IntMatrix.reindexRows_entries {ar ar' : ℕ} (h : ar = ar') (C : IntMatrix ar)
    (i : Fin ar') (j : Fin C.len) :
    (C.reindexRows h).entries i j = C.entries (i.cast h.symm) j := by rfl

/-- The 1-based rational interpolation nodes `(1, 2, …, ln)` on `Fin ln`. -/
def interpNode (ln : ℕ) (j : Fin ln) : ℚ :=
  ((j.val + 1 : ℕ) : ℚ)

/-- Evaluation of `interpNode`. -/
@[simp]
theorem interpNode_apply (ln : ℕ) (j : Fin ln) :
    interpNode ln j = ((j.val + 1 : ℕ) : ℚ) := by rfl

/-- The 1-based interpolation nodes `(1, 2, …, ln)` are pairwise distinct on `Finset.univ`. -/
theorem interpNode_injOn (ln : ℕ) : Set.InjOn (interpNode ln) (Finset.univ : Finset (Fin ln)) := by
  intro j₁ _ j₂ _ h
  simp only [interpNode_apply] at h
  have hnat : j₁.val + 1 = j₂.val + 1 := by
    exact_mod_cast h
  exact Fin.ext (by omega)

/-- A rational polynomial `P ∈ ℚ[X]` interpolates `a : Fin ln → ℤ` at `(1, 2, …, ln)` when
`P(x) = a_x` for every `x ∈ [ln]` (Definition `defn.interpolation`). -/
def Interpolates {ln : ℕ} (a : Fin ln → ℤ) (P : Polynomial ℚ) : Prop :=
  ∀ j : Fin ln, P.eval ((j.val + 1 : ℕ) : ℚ) = (a j : ℚ)

/-- Characterization of `Interpolates` in terms of `rangeSet ln = {1, …, ln}`. -/
theorem interpolates_iff_rangeSet {ln : ℕ} (a : Fin ln → ℤ) (P : Polynomial ℚ) :
    Interpolates a P ↔
      ∀ x (hx : x ∈ rangeSet ln),
        P.eval (x : ℚ) = (a ⟨x - 1, by have h := mem_rangeSet.mp hx; omega⟩ : ℚ) := by
  constructor
  · intro hP x hx
    have hmem := mem_rangeSet.mp hx
    have hval := hP ⟨x - 1, by omega⟩
    have hxEq : x - 1 + 1 = x := by omega
    simpa [hxEq] using hval
  · intro hP j
    have hj : j.val + 1 ∈ rangeSet ln := mem_rangeSet.mpr ⟨by omega, by omega⟩
    have hval := hP (j.val + 1) hj
    simpa using hval

/-- The unique Lagrange polynomial interpolant `itplnt(a₁, …, a_ln) ∈ ℚ[X]` of an integer tuple
at `(1, 2, …, ln)` (Definition `defn.interpolation`). -/
noncomputable def interpolant {ln : ℕ} (a : Fin ln → ℤ) : Polynomial ℚ :=
  Lagrange.interpolate Finset.univ (interpNode ln) (fun j ↦ (a j : ℚ))

/-- `interpolant a` interpolates `a` at every 1-based node `j.val + 1`
(Definition `defn.interpolation`). -/
theorem interpolant_eval (ln : ℕ) (a : Fin ln → ℤ) (j : Fin ln) :
    (interpolant a).eval ((j.val + 1 : ℕ) : ℚ) = (a j : ℚ) := by
  simpa [interpolant, interpNode] using
    Lagrange.eval_interpolate_at_node (r := fun j : Fin ln ↦ (a j : ℚ))
      (interpNode_injOn ln) (Finset.mem_univ j)

/-- `interpolant a` satisfies `Interpolates a`. -/
theorem interpolant_interpolates {ln : ℕ} (a : Fin ln → ℤ) :
    Interpolates a (interpolant a) :=
  fun j ↦ interpolant_eval ln a j

/-- Evaluation of `interpolant a` at any `x ∈ rangeSet ln`. -/
theorem interpolant_eval_of_mem_rangeSet {ln : ℕ} (a : Fin ln → ℤ) {x : ℕ}
    (hx : x ∈ rangeSet ln) :
    (interpolant a).eval (x : ℚ) =
      (a ⟨x - 1, by have h := mem_rangeSet.mp hx; omega⟩ : ℚ) :=
  (interpolates_iff_rangeSet a (interpolant a)).mp (interpolant_interpolates a) x hx

/-- The degree of `interpolant a` is strictly less than `ln` (so at most `ln - 1` for `ln ≥ 1`,
and `⊥` for `ln = 0`). -/
theorem degree_interpolant_lt {ln : ℕ} (a : Fin ln → ℤ) :
    (interpolant a).degree < (ln : WithBot ℕ) := by
  simpa [interpolant] using
    Lagrange.degree_interpolate_lt (r := fun j : Fin ln ↦ (a j : ℚ)) (interpNode_injOn ln)

/-- The degree of `interpolant a` is at most `ln - 1` in `WithBot ℕ`. -/
theorem degree_interpolant_le {ln : ℕ} (a : Fin ln → ℤ) :
    (interpolant a).degree ≤ ((ln - 1 : ℕ) : WithBot ℕ) := by
  simpa [interpolant] using
    Lagrange.degree_interpolate_le (r := fun j : Fin ln ↦ (a j : ℚ)) (interpNode_injOn ln)

/-- The `natDegree` of `interpolant a` is at most `ln - 1`. -/
theorem natDegree_interpolant_le {ln : ℕ} (a : Fin ln → ℤ) :
    (interpolant a).natDegree ≤ ln - 1 :=
  Polynomial.natDegree_le_of_degree_le (degree_interpolant_le a)

/-- Existence and uniqueness of the polynomial interpolant of degree `< ln` for every
`ln`-tuple of integers `a : Fin ln → ℤ` (Definition `defn.interpolation`). -/
theorem existsUnique_interpolant {ln : ℕ} (a : Fin ln → ℤ) :
    ∃! P : Polynomial ℚ, P.degree < (ln : WithBot ℕ) ∧ Interpolates a P := by
  refine ⟨interpolant a, ⟨degree_interpolant_lt a, interpolant_interpolates a⟩, ?_⟩
  rintro P ⟨hdeg, hint⟩
  exact Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ) (v := interpNode ln)
    (r := fun j : Fin ln ↦ (a j : ℚ)) (interpNode_injOn ln) (by simpa using hdeg)
    (fun j _ ↦ hint j)

/-- Existence and uniqueness of the polynomial interpolant of degree at most `ln - 1` for
every positive `ln ≥ 1` (Definition `defn.interpolation`). -/
theorem existsUnique_interpolant_of_pos {ln : ℕ} (hln : 1 ≤ ln) (a : Fin ln → ℤ) :
    ∃! P : Polynomial ℚ, P.degree ≤ ((ln - 1 : ℕ) : WithBot ℕ) ∧ Interpolates a P := by
  have hiff : ∀ P : Polynomial ℚ,
      P.degree ≤ ((ln - 1 : ℕ) : WithBot ℕ) ↔ P.degree < (ln : WithBot ℕ) := by
    intro P
    by_cases hP : P = 0
    · simp [hP]
    · rw [Polynomial.degree_eq_natDegree hP]
      simp only [Nat.cast_le, Nat.cast_lt]
      omega
  simpa [hiff] using existsUnique_interpolant a

/-! ### Interpretations, polynomial semantics, and validity judgements -/

/-- An interpretation `ς` assigns to each symbol `c : σ.Sym` an integer matrix
`ς c ∈ ℤ^{arity(c) × len(ς(c))}` (Definition `defn.the.denotation`, item 1). -/
abbrev Interp (σ : Signature.{u}) : Type u :=
  (c : σ.Sym) → IntMatrix (σ.arity c)

mutual

/-- Polynomial semantics `⟦t⟧_ς ∈ ℚ[X]` of a term `t` under interpretation `ς`
(Definition `defn.the.denotation`, item 2, and Figure `fig.polynomial.semantics`). -/
noncomputable def evalTerm {σ : Signature.{u}} (ς : Interp σ) : Term σ → Polynomial ℚ
  | .var => Polynomial.X
  | .const a => Polynomial.C (a : ℚ)
  | .add t₁ t₂ => evalTerm ς t₁ + evalTerm ς t₂
  | .mul t₁ t₂ => evalTerm ς t₁ * evalTerm ς t₂
  | .app c i t => (interpolant ((ς c).row i)).comp (evalTerm ς t)
  | .len c => Polynomial.C ((ς c).len : ℚ)
  | .reify φ => evalPred ς φ

/-- Polynomial semantics `⟦φ⟧_ς ∈ ℚ[X]` of a predicate `φ` under interpretation `ς`
(Definition `defn.the.denotation`, item 2, and Figure `fig.polynomial.semantics`). -/
noncomputable def evalPred {σ : Signature.{u}} (ς : Interp σ) : Pred σ → Polynomial ℚ
  | .eq t₁ t₂ => (evalTerm ς t₁ - evalTerm ς t₂) ^ 2
  | .and φ₁ φ₂ => evalPred ς φ₁ + evalPred ς φ₂
  | .or φ₁ φ₂ => evalPred ς φ₁ * evalPred ς φ₂
  | .forallMat c φ =>
      Polynomial.C (∑ x ∈ rangeSet (ς c).len, (evalPred ς φ).eval (x : ℚ))
  | .matLt c i t =>
      if ∀ j : Fin (ς c).len,
          ((ς c).entries i j : ℚ) < (evalTerm ς t).eval ((j.val + 1 : ℕ) : ℚ)
      then 0 else 1
  | .ltMat t c i =>
      if ∀ j : Fin (ς c).len,
          (evalTerm ς t).eval ((j.val + 1 : ℕ) : ℚ) < ((ς c).entries i j : ℚ)
      then 0 else 1

end

/-- Semantics of `Term.var`. -/
@[simp] theorem evalTerm_var {σ : Signature.{u}} (ς : Interp σ) :
    evalTerm ς .var = Polynomial.X := by rfl

/-- Semantics of `Term.const`. -/
@[simp] theorem evalTerm_const {σ : Signature.{u}} (ς : Interp σ) (a : ℤ) :
    evalTerm ς (.const a) = Polynomial.C (a : ℚ) := by rfl

/-- Semantics of `Term.add`. -/
@[simp] theorem evalTerm_add {σ : Signature.{u}} (ς : Interp σ) (t₁ t₂ : Term σ) :
    evalTerm ς (.add t₁ t₂) = evalTerm ς t₁ + evalTerm ς t₂ := by rfl

/-- Semantics of `Term.mul`. -/
@[simp] theorem evalTerm_mul {σ : Signature.{u}} (ς : Interp σ) (t₁ t₂ : Term σ) :
    evalTerm ς (.mul t₁ t₂) = evalTerm ς t₁ * evalTerm ς t₂ := by rfl

/-- Semantics of `Term.app`. -/
@[simp] theorem evalTerm_app {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) (t : Term σ) :
    evalTerm ς (.app c i t) = (interpolant ((ς c).row i)).comp (evalTerm ς t) := by rfl

/-- Semantics of `Term.len`. -/
@[simp] theorem evalTerm_len {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym) :
    evalTerm ς (.len c) = Polynomial.C ((ς c).len : ℚ) := by rfl

/-- Semantics of `Term.reify`. -/
@[simp] theorem evalTerm_reify {σ : Signature.{u}} (ς : Interp σ) (φ : Pred σ) :
    evalTerm ς (.reify φ) = evalPred ς φ := by rfl

/-- Semantics of `Pred.eq`. -/
@[simp] theorem evalPred_eq {σ : Signature.{u}} (ς : Interp σ) (t₁ t₂ : Term σ) :
    evalPred ς (.eq t₁ t₂) = (evalTerm ς t₁ - evalTerm ς t₂) ^ 2 := by rfl

/-- Semantics of `Pred.and`. -/
@[simp] theorem evalPred_and {σ : Signature.{u}} (ς : Interp σ) (φ₁ φ₂ : Pred σ) :
    evalPred ς (.and φ₁ φ₂) = evalPred ς φ₁ + evalPred ς φ₂ := by rfl

/-- Semantics of `Pred.or`. -/
@[simp] theorem evalPred_or {σ : Signature.{u}} (ς : Interp σ) (φ₁ φ₂ : Pred σ) :
    evalPred ς (.or φ₁ φ₂) = evalPred ς φ₁ * evalPred ς φ₂ := by rfl

/-- Semantics of `Pred.forallMat`. -/
@[simp] theorem evalPred_forallMat {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym) (φ : Pred σ) :
    evalPred ς (.forallMat c φ) =
      Polynomial.C (∑ x ∈ rangeSet (ς c).len, (evalPred ς φ).eval (x : ℚ)) := by rfl

/-- Semantics of `Pred.matLt`. -/
@[simp] theorem evalPred_matLt {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) (t : Term σ) :
    evalPred ς (.matLt c i t) =
      if ∀ j : Fin (ς c).len,
          ((ς c).entries i j : ℚ) < (evalTerm ς t).eval ((j.val + 1 : ℕ) : ℚ)
      then 0 else 1 := by rfl

/-- Semantics of `Pred.ltMat`. -/
@[simp] theorem evalPred_ltMat {σ : Signature.{u}} (ς : Interp σ) (t : Term σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) :
    evalPred ς (.ltMat t c i) =
      if ∀ j : Fin (ς c).len,
          (evalTerm ς t).eval ((j.val + 1 : ℕ) : ℚ) < ((ς c).entries i j : ℚ)
      then 0 else 1 := by rfl

/-- Semantics of the two-sided range-check abbreviation `Pred.rangeCheck`. -/
theorem evalPred_rangeCheck {σ : Signature.{u}} (ς : Interp σ) (t₁ : Term σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) (t₂ : Term σ) :
    evalPred ς (Pred.rangeCheck t₁ c i t₂) =
      evalPred ς (.ltMat (.add t₁ (.const (-1))) c i) +
        evalPred ς (.matLt c i (.add t₂ (.const 1))) := by rfl

/-- Semantics of `Pred.truePred` is the zero polynomial `0`
(Example `xmpl.simplest.example.semantics`). -/
@[simp] theorem evalPred_truePred {σ : Signature.{u}} (ς : Interp σ) :
    evalPred ς (.truePred) = 0 := by
  simp [Pred.truePred]

/-- Semantics of `Pred.falsePred` is the constant polynomial `1`
(Example `xmpl.simplest.example.semantics`). -/
@[simp] theorem evalPred_falsePred {σ : Signature.{u}} (ς : Interp σ) :
    evalPred ς (.falsePred) = 1 := by
  simp [Pred.falsePred]

/-- Evaluating `evalTerm ς (.app c i t)` at `x : ℚ` composes `interpolant ((ς c).row i)` with
`(evalTerm ς t).eval x`. -/
theorem eval_evalTerm_app {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) (t : Term σ) (x : ℚ) :
    (evalTerm ς (.app c i t)).eval x =
      (interpolant ((ς c).row i)).eval ((evalTerm ς t).eval x) := by
  simp [Polynomial.eval_comp]

/-- Evaluating `evalTerm ς (.app c i .var)` at a column node `j.val + 1` recovers the integer
matrix entry `(ς c).entries i j`. -/
theorem eval_evalTerm_app_var {σ : Signature.{u}} (ς : Interp σ) (c : σ.Sym)
    (i : Fin (σ.arity c)) (j : Fin (ς c).len) :
    (evalTerm ς (.app c i .var)).eval ((j.val + 1 : ℕ) : ℚ) = ((ς c).entries i j : ℚ) := by
  simpa [eval_evalTerm_app] using interpolant_eval (ς c).len ((ς c).row i) j

/-- Validity judgement `x ⊨_ς φ` for `x ∈ ℤ`, defined as `⟦φ⟧_ς(x) = 0`
(Definition `defn.the.denotation`, item 3). -/
def ValidAt {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) (φ : Pred σ) : Prop :=
  (evalPred ς φ).eval (x : ℚ) = 0

/-- Characterization of `ValidAt ς x φ` as vanishing of `⟦φ⟧_ς` at `x`. -/
theorem validAt_iff {σ : Signature.{u}} (ς : Interp σ) (x : ℤ) (φ : Pred σ) :
    ValidAt ς x φ ↔ (evalPred ς φ).eval (x : ℚ) = 0 := by rfl

/-- Validity judgement `⊨_ς φ` for closed predicates, defined as `⟦φ⟧_ς(0) = 0`
(Definition `defn.the.denotation`, item 3). -/
def ValidClosed {σ : Signature.{u}} (ς : Interp σ) (φ : Pred σ) : Prop :=
  (evalPred ς φ).eval 0 = 0

/-- Characterization of `ValidClosed ς φ` as vanishing of `⟦φ⟧_ς` at `0`. -/
theorem validClosed_iff {σ : Signature.{u}} (ς : Interp σ) (φ : Pred σ) :
    ValidClosed ς φ ↔ (evalPred ς φ).eval 0 = 0 := by rfl

/-- `ValidClosed ς φ` coincides with `ValidAt ς 0 φ`. -/
theorem validClosed_iff_validAt_zero {σ : Signature.{u}} (ς : Interp σ) (φ : Pred σ) :
    ValidClosed ς φ ↔ ValidAt ς 0 φ := by
  simp [ValidClosed, ValidAt]

mutual

/-- Every closed term denotes a constant polynomial in `ℚ[X]`. -/
theorem evalTerm_closed_const {σ : Signature.{u}} (ς : Interp σ) :
    ∀ t : Term σ, t.isClosed = true → ∃ q : ℚ, evalTerm ς t = Polynomial.C q
  | .var, h => by cases h
  | .const a, _ => ⟨(a : ℚ), by simp⟩
  | .add t₁ t₂, h => by
    simp only [Term.isClosed_add, Bool.and_eq_true] at h
    rcases evalTerm_closed_const ς t₁ h.1 with ⟨q₁, hq₁⟩
    rcases evalTerm_closed_const ς t₂ h.2 with ⟨q₂, hq₂⟩
    exact ⟨q₁ + q₂, by simp [hq₁, hq₂]⟩
  | .mul t₁ t₂, h => by
    simp only [Term.isClosed_mul, Bool.and_eq_true] at h
    rcases evalTerm_closed_const ς t₁ h.1 with ⟨q₁, hq₁⟩
    rcases evalTerm_closed_const ς t₂ h.2 with ⟨q₂, hq₂⟩
    exact ⟨q₁ * q₂, by simp [hq₁, hq₂]⟩
  | .app c i t, h => by
    rcases evalTerm_closed_const ς t h with ⟨q, hq⟩
    exact ⟨(interpolant ((ς c).row i)).eval q, by simp [hq, Polynomial.comp_C]⟩
  | .len c, _ => ⟨((ς c).len : ℚ), by simp⟩
  | .reify φ, h => evalPred_closed_const ς φ h

/-- Every closed predicate denotes a constant polynomial in `ℚ[X]` (Footnote 2 of
Definition `defn.the.denotation`). -/
theorem evalPred_closed_const {σ : Signature.{u}} (ς : Interp σ) :
    ∀ φ : Pred σ, φ.isClosed = true → ∃ q : ℚ, evalPred ς φ = Polynomial.C q
  | .eq t₁ t₂, h => by
    simp only [Pred.isClosed_eq, Bool.and_eq_true] at h
    rcases evalTerm_closed_const ς t₁ h.1 with ⟨q₁, hq₁⟩
    rcases evalTerm_closed_const ς t₂ h.2 with ⟨q₂, hq₂⟩
    exact ⟨(q₁ - q₂) ^ 2, by simp [hq₁, hq₂]⟩
  | .and φ₁ φ₂, h => by
    simp only [Pred.isClosed_and, Bool.and_eq_true] at h
    rcases evalPred_closed_const ς φ₁ h.1 with ⟨q₁, hq₁⟩
    rcases evalPred_closed_const ς φ₂ h.2 with ⟨q₂, hq₂⟩
    exact ⟨q₁ + q₂, by simp [hq₁, hq₂]⟩
  | .or φ₁ φ₂, h => by
    simp only [Pred.isClosed_or, Bool.and_eq_true] at h
    rcases evalPred_closed_const ς φ₁ h.1 with ⟨q₁, hq₁⟩
    rcases evalPred_closed_const ς φ₂ h.2 with ⟨q₂, hq₂⟩
    exact ⟨q₁ * q₂, by simp [hq₁, hq₂]⟩
  | .forallMat c φ, _ =>
    ⟨∑ x ∈ rangeSet (ς c).len, (evalPred ς φ).eval (x : ℚ), by simp⟩
  | .matLt c i t, _ => by
    simp only [evalPred_matLt]
    split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  | .ltMat t c i, _ => by
    simp only [evalPred_ltMat]
    split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

end

/-- For a closed predicate `φ`, the polynomial `⟦φ⟧_ς` takes the same value at every `x, x' ∈ ℚ`
(Footnote 2 of Definition `defn.the.denotation`). -/
theorem evalPred_closed_eval_eq {σ : Signature.{u}} (ς : Interp σ) {φ : Pred σ}
    (hφ : φ.isClosed = true) (x x' : ℚ) :
    (evalPred ς φ).eval x = (evalPred ς φ).eval x' := by
  rcases evalPred_closed_const ς φ hφ with ⟨q, hq⟩
  simp [hq]

/-- For a closed predicate `φ`, `ValidClosed ς φ` is equivalent to `ValidAt ς x φ` at any
integer evaluation point `x : ℤ` (Footnote 2 of Definition `defn.the.denotation`). -/
theorem validClosed_iff_validAt {σ : Signature.{u}} (ς : Interp σ) {φ : Pred σ}
    (hφ : φ.isClosed = true) (x : ℤ) :
    ValidClosed ς φ ↔ ValidAt ς x φ := by
  simp only [ValidClosed, ValidAt, evalPred_closed_eval_eq ς hφ 0 (x : ℚ)]

/-- For a closed predicate `φ`, `ValidClosed ς φ` holds iff `evalPred ς φ = 0`. -/
theorem validClosed_iff_evalPred_eq_zero {σ : Signature.{u}} (ς : Interp σ) {φ : Pred σ}
    (hφ : φ.isClosed = true) :
    ValidClosed ς φ ↔ evalPred ς φ = 0 := by
  rcases evalPred_closed_const ς φ hφ with ⟨q, hq⟩
  simp [ValidClosed, hq]

end Papers.arxiv_2606_23768
