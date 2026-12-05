module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Ramani, Shlok Kumar, "An Optimal
   14-Symbol Hybrid Basis for BCH-Algebras", arXiv:2603.29137, https://arxiv.org/abs/2603.29137v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_29137.Equivalence

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Equational Symbol-Count Calculus and Three-Variable Soundness Reduction

This module formalizes the syntactic symbol-count calculus and variable-count reduction underlying
Section 4 of Mahesh Ramani and Shlok Kumar, *An Optimal 14-Symbol Hybrid Basis for BCH-Algebras*
(`arXiv:2603.29137v1`). Specifically:

1. We establish a canonical isomorphism `equivBinTerm` between first-order terms
   `FirstOrder.Language.bch.Term α` and binary syntax trees `BinTerm α`.
2. We formalize the leaf count `L`, binary operation count `L - 2`, and total symbol count `2L - 2`
   of well-formed type-`(2, 0)` equations, proving parity (`Even`), structural impossibility of
   13-symbol equations, the equivalence `< 14 ↔ ≤ 12 ↔ L ≤ 7`, and the exact counts `4` for `(B1)`
   and `14` for `(G)`.
3. Using the finite 8-element additive-group subtraction BCH-algebra `ZMod 8`
   (`BCHAlgebra.ofAddCommGroup (ZMod 8)`), we prove that every `ZMod 8`-sound finitary equation of
   fewer than `14` symbols (over an arbitrary arity `n : ℕ`) has balanced integer signed weights on
   every variable, even occurrence count per variable, and hence at most `3` distinct occurring
   variables, yielding an exact semantic equivalence with a 3-variable equation over `Fin 3`.

## Main declarations

- `Papers.arxiv_2603_29137.BinTerm`, `Papers.arxiv_2603_29137.equivBinTerm`: binary term syntax
  tree and canonical equivalence with `FirstOrder.Language.bch.Term α`.
- `Papers.arxiv_2603_29137.termLeafCount`, `Papers.arxiv_2603_29137.termOpCount`,
  `Papers.arxiv_2603_29137.termSymbolCount`, `Papers.arxiv_2603_29137.eqLeafCount`,
  `Papers.arxiv_2603_29137.eqOpCount`, `Papers.arxiv_2603_29137.eqSymbolCount`,
  `Papers.arxiv_2603_29137.finEqLeafCount`, `Papers.arxiv_2603_29137.finEqOpCount`,
  `Papers.arxiv_2603_29137.finEqSymbolCount`: leaf, operation, and symbol count metrics.
- `Papers.arxiv_2603_29137.eqOpCount_eq_sub_two`,
  `Papers.arxiv_2603_29137.eqSymbolCount_eq_two_mul_leafCount_sub_two`,
  `Papers.arxiv_2603_29137.even_eqSymbolCount`,
  `Papers.arxiv_2603_29137.not_eqSymbolCount_eq_thirteen`,
  `Papers.arxiv_2603_29137.eqSymbolCount_lt_fourteen_iff`,
  `Papers.arxiv_2603_29137.finEqSymbolCount_bchB1Eq`,
  `Papers.arxiv_2603_29137.finEqSymbolCount_axiomGEq`: Section 4 symbol-count identities.
- `Papers.arxiv_2603_29137.BinTerm.signedWeight`, `Papers.arxiv_2603_29137.BinTerm.occCount`,
  `Papers.arxiv_2603_29137.threeVar_reduction_of_zmod8_sound`: reduction of arbitrary-arity
  `ZMod 8`-sound equations with `≤ 7` leaves to `Fin 3`.

## Source correspondence

Corresponds to `14-BCH-Axiom.tex` (`arXiv:2603.29137v1`):

- Section 4, paragraphs 2–4 (`14-BCH-Axiom.tex:192-197`): `termLeafCount`, `termOpCount`,
  `termSymbolCount`, `eqOpCount_eq_sub_two`, `eqSymbolCount_eq_two_mul_leafCount_sub_two`,
  `even_eqSymbolCount`, `not_eqSymbolCount_eq_thirteen`, `eqSymbolCount_lt_fourteen_iff`,
  `finEqSymbolCount_bchB1Eq`, `finEqSymbolCount_axiomGEq`, `threeVar_reduction_of_zmod8_sound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29137

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Binary Syntax Trees and Equivalence with `Language.bch.Term` -/

/-- Explicit inductive syntax tree for algebraic terms of type `(2, 0)` over variable set `α`. -/
inductive BinTerm (α : Type u) : Type u
  /-- Constant leaf `0`. -/ | zero : BinTerm α
  /-- Variable leaf `a`. -/ | var (a : α) : BinTerm α
  /-- Binary operation node `l * r`. -/ | mul (l r : BinTerm α) : BinTerm α
  deriving DecidableEq, Repr

namespace BinTerm

/-- Evaluate a `BinTerm α` in an algebra `(M, op, z)` under valuation `v : α → M`. -/
@[expose]
def eval {α : Type u} {M : Type w} (z : M) (op : M → M → M) (v : α → M) : BinTerm α → M
  | .zero => z
  | .var a => v a
  | .mul l r => op (eval z op v l) (eval z op v r)

@[simp]
theorem eval_zero {α : Type u} {M : Type w} (z : M) (op : M → M → M) (v : α → M) :
    eval z op v (.zero : BinTerm α) = z := rfl

@[simp]
theorem eval_var {α : Type u} {M : Type w} (z : M) (op : M → M → M) (v : α → M) (a : α) :
    eval z op v (.var a) = v a := rfl

@[simp]
theorem eval_mul {α : Type u} {M : Type w} (z : M) (op : M → M → M) (v : α → M)
    (l r : BinTerm α) :
    eval z op v (.mul l r) = op (eval z op v l) (eval z op v r) := rfl

/-- Functorial variable renaming on `BinTerm`. -/
@[expose]
def map {α : Type u} {β : Type v} (f : α → β) : BinTerm α → BinTerm β
  | .zero => .zero
  | .var a => .var (f a)
  | .mul l r => .mul (map f l) (map f r)

@[simp]
theorem map_zero {α : Type u} {β : Type v} (f : α → β) :
    (BinTerm.zero : BinTerm α).map f = .zero := rfl

@[simp]
theorem map_var {α : Type u} {β : Type v} (f : α → β) (a : α) :
    (BinTerm.var a).map f = .var (f a) := rfl

@[simp]
theorem map_mul {α : Type u} {β : Type v} (f : α → β) (l r : BinTerm α) :
    (BinTerm.mul l r).map f = .mul (l.map f) (r.map f) := rfl

@[simp]
theorem eval_map {α : Type u} {β : Type v} {M : Type w} (f : α → β) (z : M) (op : M → M → M)
    (v : β → M) (t : BinTerm α) :
    eval z op v (t.map f) = eval z op (v ∘ f) t := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | mul _ _ ihl ihr => simp [ihl, ihr]

/-- Convert `BinTerm α` to `Language.bch.Term α`. -/
@[expose]
def toTerm {α : Type u} : BinTerm α → Language.bch.Term α
  | .zero => bchTermZero
  | .var a => Term.var a
  | .mul l r => bchTermMul l.toTerm r.toTerm

@[simp]
theorem toTerm_zero {α : Type u} :
    (BinTerm.zero : BinTerm α).toTerm = bchTermZero := rfl

@[simp]
theorem toTerm_var {α : Type u} (a : α) :
    (BinTerm.var a).toTerm = Term.var a := rfl

@[simp]
theorem toTerm_mul {α : Type u} (l r : BinTerm α) :
    (BinTerm.mul l r).toTerm = bchTermMul l.toTerm r.toTerm := rfl

/-- Convert `Language.bch.Term α` to `BinTerm α`. -/
@[expose]
def ofTerm {α : Type u} : Language.bch.Term α → BinTerm α
  | Term.var a => .var a
  | Term.func BchFunc.zero _ => .zero
  | Term.func BchFunc.mul ts => .mul (ofTerm (ts 0)) (ofTerm (ts 1))

@[simp]
theorem ofTerm_toTerm {α : Type u} (t : BinTerm α) : ofTerm t.toTerm = t := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | mul _ _ ihl ihr => simp [bchTermMul_def, Functions.apply₂, ofTerm, ihl, ihr]

@[simp]
theorem toTerm_ofTerm {α : Type u} (t : Language.bch.Term α) : (ofTerm t).toTerm = t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f with
    | zero =>
      simp only [ofTerm, toTerm_zero, bchTermZero_def, Constants.term]
      congr 1
      exact Subsingleton.elim _ _
    | mul =>
      simp only [ofTerm, toTerm_mul, bchTermMul_def, Functions.apply₂, ih]
      congr 1
      funext i
      fin_cases i <;> rfl

/-- Realizing `t.toTerm` in a `Language.bch.Structure M` agrees with `BinTerm.eval`. -/
@[simp]
theorem realize_toTerm {α : Type u} {M : Type w} [Language.bch.Structure M]
    (v : α → M) (t : BinTerm α) :
    t.toTerm.realize v =
      eval (Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0)
        (fun x y ↦ Structure.funMap (L := Language.bch) bchMulFunc ![x, y]) v t := by
  induction t with
  | zero => simp
  | var _ => rfl
  | mul _ _ ihl ihr => simp [ihl, ihr]

/-- Realizing `s : Language.bch.Term α` agrees with `BinTerm.eval` on `ofTerm s`. -/
theorem realize_eq_eval_ofTerm {α : Type u} {M : Type w} [Language.bch.Structure M]
    (v : α → M) (s : Language.bch.Term α) :
    s.realize v =
      eval (Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0)
        (fun x y ↦ Structure.funMap (L := Language.bch) bchMulFunc ![x, y]) v (ofTerm s) := by
  conv_lhs => rw [← toTerm_ofTerm s]
  exact realize_toTerm v (ofTerm s)

/-- Number of leaves (variables and `0` constants) in a `BinTerm`. -/
@[expose]
def leafCount {α : Type u} : BinTerm α → ℕ
  | .zero => 1
  | .var _ => 1
  | .mul l r => leafCount l + leafCount r

@[simp]
theorem leafCount_zero {α : Type u} : (BinTerm.zero : BinTerm α).leafCount = 1 := rfl

@[simp]
theorem leafCount_var {α : Type u} (a : α) : (BinTerm.var a).leafCount = 1 := rfl

@[simp]
theorem leafCount_mul {α : Type u} (l r : BinTerm α) :
    (BinTerm.mul l r).leafCount = l.leafCount + r.leafCount := rfl

/-- Number of binary operations in a `BinTerm`. -/
@[expose]
def opCount {α : Type u} : BinTerm α → ℕ
  | .zero => 0
  | .var _ => 0
  | .mul l r => opCount l + opCount r + 1

@[simp]
theorem opCount_zero {α : Type u} : (BinTerm.zero : BinTerm α).opCount = 0 := rfl

@[simp]
theorem opCount_var {α : Type u} (a : α) : (BinTerm.var a).opCount = 0 := rfl

@[simp]
theorem opCount_mul {α : Type u} (l r : BinTerm α) :
    (BinTerm.mul l r).opCount = l.opCount + r.opCount + 1 := rfl

/-- Total number of symbols (leaves plus binary operations) in a `BinTerm`. -/
@[expose]
def symbolCount {α : Type u} (t : BinTerm α) : ℕ :=
  t.leafCount + t.opCount

@[simp]
theorem leafCount_map {α : Type u} {β : Type v} (f : α → β) (t : BinTerm α) :
    (t.map f).leafCount = t.leafCount := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | mul _ _ ihl ihr => simp [ihl, ihr]

@[simp]
theorem opCount_map {α : Type u} {β : Type v} (f : α → β) (t : BinTerm α) :
    (t.map f).opCount = t.opCount := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | mul _ _ ihl ihr => simp [ihl, ihr]

/-- Every `BinTerm` has at least one leaf. -/
theorem one_le_leafCount {α : Type u} (t : BinTerm α) : 1 ≤ t.leafCount := by
  induction t with
  | zero => exact le_refl 1
  | var _ => exact le_refl 1
  | mul _ _ ihl _ =>
    simp only [leafCount_mul]
    omega

/-- A `BinTerm` with `L` leaves contains `L - 1` binary operations (`opCount + 1 = leafCount`). -/
theorem opCount_add_one {α : Type u} (t : BinTerm α) : t.opCount + 1 = t.leafCount := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | mul _ _ ihl ihr =>
    simp only [opCount_mul, leafCount_mul]
    omega

end BinTerm

/-- Canonical bijection between `Language.bch.Term α` and `BinTerm α`. -/
def equivBinTerm (α : Type u) : Language.bch.Term α ≃ BinTerm α where
  toFun := BinTerm.ofTerm
  invFun := BinTerm.toTerm
  left_inv := BinTerm.toTerm_ofTerm
  right_inv := BinTerm.ofTerm_toTerm

@[simp]
theorem equivBinTerm_apply {α : Type u} (t : Language.bch.Term α) :
    equivBinTerm α t = BinTerm.ofTerm t := by rfl

@[simp]
theorem equivBinTerm_symm_apply {α : Type u} (t : BinTerm α) :
    (equivBinTerm α).symm t = t.toTerm := by rfl

/-! ### Section 4: Leaf, Operation, and Symbol-Count Metrics on `Language.bch` -/

/-- Number of leaves (variables and `0` constants) in a `Language.bch.Term α`. -/
def termLeafCount {α : Type u} (t : Language.bch.Term α) : ℕ :=
  (BinTerm.ofTerm t).leafCount

theorem termLeafCount_def {α : Type u} (t : Language.bch.Term α) :
    termLeafCount t = (BinTerm.ofTerm t).leafCount := by rfl

/-- Number of binary operations `*` in a `Language.bch.Term α`. -/
def termOpCount {α : Type u} (t : Language.bch.Term α) : ℕ :=
  (BinTerm.ofTerm t).opCount

theorem termOpCount_def {α : Type u} (t : Language.bch.Term α) :
    termOpCount t = (BinTerm.ofTerm t).opCount := by rfl

/-- Total symbol count (variables, constants, and binary operations) of a `Language.bch.Term α`. -/
def termSymbolCount {α : Type u} (t : Language.bch.Term α) : ℕ :=
  termLeafCount t + termOpCount t

theorem termSymbolCount_def {α : Type u} (t : Language.bch.Term α) :
    termSymbolCount t = termLeafCount t + termOpCount t := by rfl

@[simp]
theorem termLeafCount_zero {α : Type u} :
    termLeafCount (bchTermZero : Language.bch.Term α) = 1 := by rfl

@[simp]
theorem termLeafCount_var {α : Type u} (a : α) :
    termLeafCount (Term.var a : Language.bch.Term α) = 1 := by rfl

@[simp]
theorem termLeafCount_mul {α : Type u} (t₁ t₂ : Language.bch.Term α) :
    termLeafCount (bchTermMul t₁ t₂) = termLeafCount t₁ + termLeafCount t₂ := by rfl

@[simp]
theorem termOpCount_zero {α : Type u} :
    termOpCount (bchTermZero : Language.bch.Term α) = 0 := by rfl

@[simp]
theorem termOpCount_var {α : Type u} (a : α) :
    termOpCount (Term.var a : Language.bch.Term α) = 0 := by rfl

@[simp]
theorem termOpCount_mul {α : Type u} (t₁ t₂ : Language.bch.Term α) :
    termOpCount (bchTermMul t₁ t₂) = termOpCount t₁ + termOpCount t₂ + 1 := by rfl

/-- Every `Language.bch.Term` has at least one leaf. -/
theorem one_le_termLeafCount {α : Type u} (t : Language.bch.Term α) :
    1 ≤ termLeafCount t :=
  BinTerm.one_le_leafCount (BinTerm.ofTerm t)

/-- A binary term with `L` leaves has `L - 1` binary operations (`opCount + 1 = leafCount`). -/
theorem termOpCount_add_one {α : Type u} (t : Language.bch.Term α) :
    termOpCount t + 1 = termLeafCount t :=
  BinTerm.opCount_add_one (BinTerm.ofTerm t)

/-- Combined leaf count `L` across both sides of an equation `lhs ≈ rhs`. -/
def eqLeafCount {α : Type u} (lhs rhs : Language.bch.Term α) : ℕ :=
  termLeafCount lhs + termLeafCount rhs

theorem eqLeafCount_def {α : Type u} (lhs rhs : Language.bch.Term α) :
    eqLeafCount lhs rhs = termLeafCount lhs + termLeafCount rhs := by rfl

/-- Combined binary operation count across both sides of an equation `lhs ≈ rhs`. -/
def eqOpCount {α : Type u} (lhs rhs : Language.bch.Term α) : ℕ :=
  termOpCount lhs + termOpCount rhs

theorem eqOpCount_def {α : Type u} (lhs rhs : Language.bch.Term α) :
    eqOpCount lhs rhs = termOpCount lhs + termOpCount rhs := by rfl

/-- Total symbol count (excluding `=`) across both sides of an equation `lhs ≈ rhs`. -/
def eqSymbolCount {α : Type u} (lhs rhs : Language.bch.Term α) : ℕ :=
  termSymbolCount lhs + termSymbolCount rhs

theorem eqSymbolCount_def {α : Type u} (lhs rhs : Language.bch.Term α) :
    eqSymbolCount lhs rhs = termSymbolCount lhs + termSymbolCount rhs := by rfl

/-- Every equation has at least `2` leaves in total. -/
theorem two_le_eqLeafCount {α : Type u} (lhs rhs : Language.bch.Term α) :
    2 ≤ eqLeafCount lhs rhs := by
  have h1 := one_le_termLeafCount lhs
  have h2 := one_le_termLeafCount rhs
  rw [eqLeafCount_def]
  omega

/-- An equation with `L` total leaves contains exactly `L - 2` binary operations. -/
theorem eqOpCount_eq_sub_two {α : Type u} (lhs rhs : Language.bch.Term α) :
    eqOpCount lhs rhs = eqLeafCount lhs rhs - 2 := by
  have h1 := termOpCount_add_one lhs
  have h2 := termOpCount_add_one rhs
  rw [eqOpCount_def, eqLeafCount_def]
  omega

/-- An equation with `L` total leaves has total symbol count `2L - 2`. -/
theorem eqSymbolCount_eq_two_mul_leafCount_sub_two {α : Type u}
    (lhs rhs : Language.bch.Term α) :
    eqSymbolCount lhs rhs = 2 * eqLeafCount lhs rhs - 2 := by
  have h1 := termOpCount_add_one lhs
  have h2 := termOpCount_add_one rhs
  rw [eqSymbolCount_def, termSymbolCount_def, termSymbolCount_def, eqLeafCount_def]
  omega

/-- Every well-formed algebraic equation over `Language.bch` has an even number of symbols. -/
theorem even_eqSymbolCount {α : Type u} (lhs rhs : Language.bch.Term α) :
    Even (eqSymbolCount lhs rhs) := by
  have hle := two_le_eqLeafCount lhs rhs
  rw [eqSymbolCount_eq_two_mul_leafCount_sub_two]
  refine ⟨eqLeafCount lhs rhs - 1, ?_⟩
  omega

/-- An equation of exactly `13` symbols is structurally impossible over `Language.bch`. -/
theorem not_eqSymbolCount_eq_thirteen {α : Type u} (lhs rhs : Language.bch.Term α) :
    eqSymbolCount lhs rhs ≠ 13 := by
  rcases even_eqSymbolCount lhs rhs with ⟨k, hk⟩
  omega

/-- Having strictly fewer than `14` symbols is equivalent to having `12` or fewer symbols. -/
theorem eqSymbolCount_lt_fourteen_iff {α : Type u} (lhs rhs : Language.bch.Term α) :
    eqSymbolCount lhs rhs < 14 ↔ eqSymbolCount lhs rhs ≤ 12 := by
  rcases even_eqSymbolCount lhs rhs with ⟨k, hk⟩
  omega

/-- Having `12` or fewer symbols is equivalent to having `7` or fewer total leaves. -/
theorem eqSymbolCount_le_twelve_iff_leafCount_le_seven {α : Type u}
    (lhs rhs : Language.bch.Term α) :
    eqSymbolCount lhs rhs ≤ 12 ↔ eqLeafCount lhs rhs ≤ 7 := by
  have hle := two_le_eqLeafCount lhs rhs
  rw [eqSymbolCount_eq_two_mul_leafCount_sub_two]
  omega

/-- Combined leaf count of a `Language.bch.FinEquation`. -/
def finEqLeafCount (e : Language.bch.FinEquation) : ℕ :=
  eqLeafCount e.2.1 e.2.2

theorem finEqLeafCount_def (e : Language.bch.FinEquation) :
    finEqLeafCount e = eqLeafCount e.2.1 e.2.2 := by rfl

/-- Combined operation count of a `Language.bch.FinEquation`. -/
def finEqOpCount (e : Language.bch.FinEquation) : ℕ :=
  eqOpCount e.2.1 e.2.2

theorem finEqOpCount_def (e : Language.bch.FinEquation) :
    finEqOpCount e = eqOpCount e.2.1 e.2.2 := by rfl

/-- Total symbol count of a `Language.bch.FinEquation`. -/
def finEqSymbolCount (e : Language.bch.FinEquation) : ℕ :=
  eqSymbolCount e.2.1 e.2.2

theorem finEqSymbolCount_def (e : Language.bch.FinEquation) :
    finEqSymbolCount e = eqSymbolCount e.2.1 e.2.2 := by rfl

/-- Standard axiom `(B1)` (`x * x = 0`) has `3` leaves, `1` binary operation, and `4` symbols. -/
theorem finEqSymbolCount_bchB1Eq :
    finEqLeafCount bchB1Eq = 3 ∧ finEqOpCount bchB1Eq = 1 ∧ finEqSymbolCount bchB1Eq = 4 :=
  ⟨by rfl, by rfl, by rfl⟩

/-- Proposed hybrid axiom `(G)` (`((x * y) * z) * ((x * (z * 0)) * y) = 0`) has `8` leaves,
`6` binary operations, and `14` total symbols. -/
theorem finEqSymbolCount_axiomGEq :
    finEqLeafCount axiomGEq = 8 ∧ finEqOpCount axiomGEq = 6 ∧ finEqSymbolCount axiomGEq = 14 := by
  simp [finEqLeafCount_def, finEqOpCount_def, finEqSymbolCount_def, eqLeafCount_def,
    eqOpCount_def, eqSymbolCount_def, termSymbolCount_def, axiomGEq_def, axiomGLHS_def,
    axiomGRHS_def]

/-! ### Three-Variable Reduction via Finite `(ZMod 8, -, 0)` Signed Weights -/

namespace BinTerm

/-- Number of leaf occurrences of variable `a` in `t : BinTerm α`. -/
@[expose]
def occCount {α : Type u} [DecidableEq α] (a : α) : BinTerm α → ℕ
  | .zero => 0
  | .var b => if b = a then 1 else 0
  | .mul l r => occCount a l + occCount a r

/-- Signed integer weight of variable `a` in `t` under subtraction `(ℤ, -, 0)`. -/
@[expose]
def signedWeight {α : Type u} [DecidableEq α] (a : α) : BinTerm α → ℤ
  | .zero => 0
  | .var b => if b = a then 1 else 0
  | .mul l r => signedWeight a l - signedWeight a r

@[simp]
theorem signedWeight_zero {α : Type u} [DecidableEq α] (a : α) :
    signedWeight a (BinTerm.zero : BinTerm α) = 0 := rfl

@[simp]
theorem signedWeight_var {α : Type u} [DecidableEq α] (a b : α) :
    signedWeight a (BinTerm.var b) = if b = a then 1 else 0 := rfl

@[simp]
theorem signedWeight_mul {α : Type u} [DecidableEq α] (a : α) (l r : BinTerm α) :
    signedWeight a (BinTerm.mul l r) = signedWeight a l - signedWeight a r := rfl

/-- Finite set of variables occurring in `t : BinTerm α`. -/
@[expose]
def varsFinset {α : Type u} [DecidableEq α] : BinTerm α → Finset α
  | .zero => ∅
  | .var a => {a}
  | .mul l r => varsFinset l ∪ varsFinset r

/-- Evaluation depends only on the values of `v` at variables in `varsFinset t`. -/
theorem eval_congr_vars {α : Type u} [DecidableEq α] {M : Type w}
    (z : M) (op : M → M → M) {v₁ v₂ : α → M} {t : BinTerm α}
    (hv : ∀ a ∈ t.varsFinset, v₁ a = v₂ a) :
    eval z op v₁ t = eval z op v₂ t := by
  induction t with
  | zero => rfl
  | var a => exact hv a (Finset.mem_singleton_self a)
  | mul l r ihl ihr =>
    simp only [eval_mul]
    rw [ihl (fun a ha ↦ hv a (Finset.mem_union_left _ ha)),
      ihr (fun a ha ↦ hv a (Finset.mem_union_right _ ha))]

/-- Evaluating `t` in `(ZMod 8, -, 0)` at the indicator valuation `b ↦ if b = a then 1 else 0`
yields `(signedWeight a t : ZMod 8)`. -/
theorem eval_indicator_zmod8 {α : Type u} [DecidableEq α] (a : α) (t : BinTerm α) :
    eval (0 : ZMod 8) (· - ·) (fun b ↦ if b = a then (1 : ZMod 8) else 0) t =
      (signedWeight a t : ZMod 8) := by
  induction t with
  | zero => simp
  | var b =>
    by_cases h : b = a <;> simp [h]
  | mul l r ihl ihr =>
    simp [ihl, ihr, Int.cast_sub]

/-- Absolute signed weight of `a` in `t` never exceeds `occCount a t`. -/
theorem natAbs_signedWeight_le_occCount {α : Type u} [DecidableEq α] (a : α) (t : BinTerm α) :
    (signedWeight a t).natAbs ≤ occCount a t := by
  induction t with
  | zero => simp [occCount]
  | var b => by_cases h : b = a <;> simp [occCount, h]
  | mul l r ihl ihr =>
    simp only [signedWeight_mul, occCount]
    omega

/-- Total occurrence count of `a` in `t` never exceeds `t.leafCount`. -/
theorem occCount_le_leafCount {α : Type u} [DecidableEq α] (a : α) (t : BinTerm α) :
    occCount a t ≤ t.leafCount := by
  induction t with
  | zero => simp [occCount]
  | var b => by_cases h : b = a <;> simp [occCount, h]
  | mul l r ihl ihr =>
    simp only [occCount, leafCount_mul]
    omega

/-- `signedWeight a t` and `occCount a t` have the same parity (`2 ∣ signedWeight + occCount`). -/
theorem two_dvd_signedWeight_add_occCount {α : Type u} [DecidableEq α] (a : α) (t : BinTerm α) :
    (2 : ℤ) ∣ signedWeight a t + (occCount a t : ℤ) := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | var b =>
    by_cases h : b = a
    · simp [occCount, h]
    · simp [occCount, h]
  | mul l r ihl ihr =>
    rcases ihl with ⟨kl, hkl⟩
    rcases ihr with ⟨kr, hkr⟩
    refine ⟨kl - kr + (occCount a r : ℤ), ?_⟩
    simp only [signedWeight_mul, occCount, Nat.cast_add]
    omega

/-- A variable `a` belongs to `t.varsFinset` iff `1 ≤ occCount a t`. -/
theorem mem_varsFinset_iff_one_le_occCount {α : Type u} [DecidableEq α]
    (a : α) (t : BinTerm α) :
    a ∈ t.varsFinset ↔ 1 ≤ occCount a t := by
  induction t with
  | zero => simp [varsFinset, occCount]
  | var b =>
    by_cases h : a = b
    · subst h; simp [varsFinset, occCount]
    · have hba : b ≠ a := Ne.symm h
      simp [varsFinset, occCount, h, hba]
  | mul l r ihl ihr =>
    simp only [varsFinset, Finset.mem_union, occCount, ihl, ihr]
    omega

/-- For any finite set `S : Finset α`, the sum of `occCount a t` over `a ∈ S` is bounded by
`t.leafCount`. -/
theorem sum_occCount_le_leafCount {α : Type u} [DecidableEq α]
    (S : Finset α) (t : BinTerm α) :
    (∑ a ∈ S, occCount a t) ≤ t.leafCount := by
  induction t with
  | zero => simp [occCount]
  | var b =>
    simp only [occCount, leafCount_var]
    by_cases hb : b ∈ S
    · rw [Finset.sum_ite_eq S b (fun _ ↦ 1)]
      simp [hb]
    · have h0 : ∀ x ∈ S, (if b = x then 1 else 0) = 0 := by
        intro x hx
        have hne : b ≠ x := fun h ↦ hb (h ▸ hx)
        simp [hne]
      rw [Finset.sum_eq_zero h0]
      omega
  | mul l r ihl ihr =>
    simp only [occCount, leafCount_mul, Finset.sum_add_distrib]
    omega

/-- Variable set of a renamed `BinTerm` is the image of `varsFinset`. -/
theorem varsFinset_map {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    (f : α → β) (t : BinTerm α) :
    (t.map f).varsFinset = t.varsFinset.image f := by
  induction t with
  | zero => rfl
  | var _ => simp [varsFinset]
  | mul _ _ ihl ihr => simp [varsFinset, ihl, ihr, Finset.image_union]

/-- Variable renaming injective on `t.varsFinset` preserves `signedWeight`. -/
theorem signedWeight_map_of_injOn {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    {f : α → β} {t : BinTerm α} {a : α}
    (hinj : ∀ x ∈ t.varsFinset, f x = f a → x = a) :
    signedWeight (f a) (t.map f) = signedWeight a t := by
  induction t with
  | zero => rfl
  | var x =>
    simp only [map_var, signedWeight_var]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hfx : f x ≠ f a := fun hf ↦ hxa (hinj x (Finset.mem_singleton_self x) hf)
      simp [hxa, hfx]
  | mul l r ihl ihr =>
    simp only [map_mul, signedWeight_mul]
    rw [ihl (fun x hx ↦ hinj x (Finset.mem_union_left _ hx)),
      ihr (fun x hx ↦ hinj x (Finset.mem_union_right _ hx))]

/-- Variables not occurring in `t.varsFinset` have zero `signedWeight`. -/
theorem signedWeight_eq_zero_of_not_mem {α : Type u} [DecidableEq α]
    {a : α} {t : BinTerm α} (ha : a ∉ t.varsFinset) :
    signedWeight a t = 0 := by
  induction t with
  | zero => rfl
  | var b =>
    have hne : b ≠ a := fun h ↦ ha (by simp [varsFinset, h])
    simp [hne]
  | mul l r ihl ihr =>
    simp only [varsFinset, Finset.mem_union, not_or] at ha
    simp [ihl ha.1, ihr ha.2]

end BinTerm

/-- Canonical `Language.bch.Structure` on `ZMod 8` induced by its subtraction BCH-algebra. -/
@[instance_reducible]
def zmod8BchStructure : Language.bch.Structure (ZMod 8) :=
  @BCHAlgebra.toBchStructure (ZMod 8) (BCHAlgebra.ofAddCommGroup (ZMod 8))

/-- Definitional equality for `zmod8BchStructure`. -/
theorem zmod8BchStructure_def :
    zmod8BchStructure =
      @BCHAlgebra.toBchStructure (ZMod 8) (BCHAlgebra.ofAddCommGroup (ZMod 8)) := by rfl

/-- Any finitary equation `e` with at most `7` total leaves that holds in `(ZMod 8, -, 0)` has
at most `3` distinct occurring variables and is semantically equivalent across **every**
`Language.bch.Structure M` to a 3-variable equation `(lhs₃, rhs₃)` over `Fin 3` with the same leaf
counts and balanced `signedWeight` on `Fin 3`. -/
theorem threeVar_reduction_of_zmod8_sound (e : Language.bch.FinEquation)
    (hL : finEqLeafCount e ≤ 7)
    (hZ : @SatisfiesEquation Language.bch (ZMod 8) zmod8BchStructure (Fin e.1) e.2.1 e.2.2) :
    ∃ lhs₃ rhs₃ : BinTerm (Fin 3),
      lhs₃.leafCount = termLeafCount e.2.1 ∧
      rhs₃.leafCount = termLeafCount e.2.2 ∧
      (∀ j : Fin 3, BinTerm.signedWeight j lhs₃ = BinTerm.signedWeight j rhs₃) ∧
      (∀ (M : Type w) [Language.bch.Structure M],
        SatisfiesEquation M e.2.1 e.2.2 ↔
          SatisfiesEquation M lhs₃.toTerm rhs₃.toTerm) := by
  let lhs := BinTerm.ofTerm e.2.1
  let rhs := BinTerm.ofTerm e.2.2
  have hLeafSum : lhs.leafCount + rhs.leafCount ≤ 7 := hL
  have hWeightEq : ∀ a : Fin e.1, BinTerm.signedWeight a lhs = BinTerm.signedWeight a rhs := by
    intro a
    let _ : Language.bch.Structure (ZMod 8) := zmod8BchStructure
    rw [satisfiesEquation_iff] at hZ
    have hv := hZ (fun b ↦ if b = a then (1 : ZMod 8) else 0)
    rw [BinTerm.realize_eq_eval_ofTerm, BinTerm.realize_eq_eval_ofTerm] at hv
    have h0z : @Structure.funMap Language.bch (ZMod 8) zmod8BchStructure 0 bchZeroFunc Fin.elim0 =
        (0 : ZMod 8) := BCHAlgebra.ofAddCommGroup_zero (ZMod 8)
    have hmz : (fun x y : ZMod 8 ↦ @Structure.funMap Language.bch (ZMod 8) zmod8BchStructure 2
        bchMulFunc ![x, y]) = (· - ·) := by
      funext x y
      exact BCHAlgebra.ofAddCommGroup_bchMul (ZMod 8) x y
    rw [h0z, hmz, BinTerm.eval_indicator_zmod8, BinTerm.eval_indicator_zmod8, ← sub_eq_zero,
      ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
    have hbL := BinTerm.natAbs_signedWeight_le_occCount a lhs
    have hbR := BinTerm.natAbs_signedWeight_le_occCount a rhs
    have hoL := BinTerm.occCount_le_leafCount a lhs
    have hoR := BinTerm.occCount_le_leafCount a rhs
    rcases hv with ⟨k, hk⟩
    have hk' : BinTerm.signedWeight a lhs - BinTerm.signedWeight a rhs = 8 * k := hk
    omega
  let S : Finset (Fin e.1) := lhs.varsFinset ∪ rhs.varsFinset
  have hTwoLe : ∀ a ∈ S, 2 ≤ BinTerm.occCount a lhs + BinTerm.occCount a rhs := by
    intro a ha
    have hpos : 1 ≤ BinTerm.occCount a lhs + BinTerm.occCount a rhs := by
      rcases Finset.mem_union.mp ha with haL | haR
      · have h1 := (BinTerm.mem_varsFinset_iff_one_le_occCount a lhs).mp haL
        omega
      · have h1 := (BinTerm.mem_varsFinset_iff_one_le_occCount a rhs).mp haR
        omega
    rcases BinTerm.two_dvd_signedWeight_add_occCount a lhs with ⟨kl, hkl⟩
    rcases BinTerm.two_dvd_signedWeight_add_occCount a rhs with ⟨kr, hkr⟩
    have hw := hWeightEq a
    omega
  have hCard : S.card ≤ 3 := by
    have hsum1 : 2 * S.card ≤ ∑ a ∈ S, (BinTerm.occCount a lhs + BinTerm.occCount a rhs) := by
      simpa [Nat.mul_comm] using Finset.card_nsmul_le_sum S _ 2 hTwoLe
    have hsum2 : (∑ a ∈ S, (BinTerm.occCount a lhs + BinTerm.occCount a rhs)) ≤
        lhs.leafCount + rhs.leafCount := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add (BinTerm.sum_occCount_le_leafCount S lhs)
        (BinTerm.sum_occCount_le_leafCount S rhs)
    omega
  let l : List (Fin e.1) := S.sort (· ≤ ·)
  have hlen : l.length ≤ 3 := by
    rw [Finset.length_sort]
    exact hCard
  have hmem_l : ∀ a : Fin e.1, a ∈ l ↔ a ∈ S := fun _ ↦ Finset.mem_sort (· ≤ ·)
  let proj : Fin e.1 → Fin 3 := fun a ↦
    if ha : a ∈ l then ⟨l.idxOf a, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem ha) hlen⟩
    else 0
  have hproj_inj : ∀ x ∈ S, ∀ y ∈ S, proj x = proj y → x = y := by
    intro x hx y hy hxy
    have hxl : x ∈ l := (hmem_l x).mpr hx
    have hyl : y ∈ l := (hmem_l y).mpr hy
    have hidx : l.idxOf x = l.idxOf y := by
      simpa [proj, hxl, hyl, Fin.ext_iff] using hxy
    have hx_get : l[l.idxOf x]'(List.idxOf_lt_length_of_mem hxl) = x := List.getElem_idxOf _
    have hy_get : l[l.idxOf y]'(List.idxOf_lt_length_of_mem hyl) = y := List.getElem_idxOf _
    rw [← hx_get, ← hy_get]
    simp [hidx]
  let lhs₃ := lhs.map proj
  let rhs₃ := rhs.map proj
  refine ⟨lhs₃, rhs₃, BinTerm.leafCount_map proj lhs, BinTerm.leafCount_map proj rhs, ?_, ?_⟩
  · intro j
    by_cases hj : ∃ a ∈ S, proj a = j
    · rcases hj with ⟨a, haS, rfl⟩
      have hinjL : ∀ x ∈ lhs.varsFinset, proj x = proj a → x = a :=
        fun x hx hpx ↦ hproj_inj x (Finset.mem_union_left _ hx) a haS hpx
      have hinjR : ∀ x ∈ rhs.varsFinset, proj x = proj a → x = a :=
        fun x hx hpx ↦ hproj_inj x (Finset.mem_union_right _ hx) a haS hpx
      rw [BinTerm.signedWeight_map_of_injOn hinjL, BinTerm.signedWeight_map_of_injOn hinjR,
        hWeightEq a]
    · push Not at hj
      have hnL : j ∉ lhs₃.varsFinset := by
        dsimp only [lhs₃]
        rw [BinTerm.varsFinset_map, Finset.mem_image]
        rintro ⟨a, haL, hpa⟩
        exact hj a (Finset.mem_union_left _ haL) hpa
      have hnR : j ∉ rhs₃.varsFinset := by
        dsimp only [rhs₃]
        rw [BinTerm.varsFinset_map, Finset.mem_image]
        rintro ⟨a, haR, hpa⟩
        exact hj a (Finset.mem_union_right _ haR) hpa
      rw [BinTerm.signedWeight_eq_zero_of_not_mem hnL,
        BinTerm.signedWeight_eq_zero_of_not_mem hnR]
  · intro M _
    rw [satisfiesEquation_iff, satisfiesEquation_iff]
    let z0 : M := Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0
    let mOp : M → M → M := fun x y ↦ Structure.funMap (L := Language.bch) bchMulFunc ![x, y]
    constructor
    · intro h w
      have hw := h (w ∘ proj)
      rw [BinTerm.realize_eq_eval_ofTerm, BinTerm.realize_eq_eval_ofTerm] at hw
      rw [BinTerm.realize_toTerm, BinTerm.realize_toTerm, BinTerm.eval_map, BinTerm.eval_map]
      exact hw
    · intro h v
      let w : Fin 3 → M := fun j ↦
        match l[j.1]? with
        | some i => v i
        | none => z0
      have hw_proj : ∀ a ∈ S, w (proj a) = v a := by
        intro a ha
        have hal : a ∈ l := (hmem_l a).mpr ha
        have hlt : l.idxOf a < l.length := List.idxOf_lt_length_of_mem hal
        have hget : l[l.idxOf a]? = some a := by
          rw [List.getElem?_eq_getElem hlt]
          exact congrArg some (List.getElem_idxOf hlt)
        simp [w, proj, hal, hget]
      have hw := h w
      rw [BinTerm.realize_toTerm, BinTerm.realize_toTerm, BinTerm.eval_map,
        BinTerm.eval_map] at hw
      rw [BinTerm.realize_eq_eval_ofTerm, BinTerm.realize_eq_eval_ofTerm]
      change BinTerm.eval z0 mOp v lhs = BinTerm.eval z0 mOp v rhs
      rw [BinTerm.eval_congr_vars z0 mOp (fun a ha ↦ (hw_proj a (Finset.mem_union_left _ ha)).symm),
        BinTerm.eval_congr_vars z0 mOp (fun a ha ↦ (hw_proj a (Finset.mem_union_right _ ha)).symm)]
      exact hw

end Papers.arxiv_2603_29137

end
