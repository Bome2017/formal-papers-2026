module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyeongwon Jeong, Seonghun Park, Hongseok
   Yang, "An Introduction to Razborov's Flag Algebra as a Proof System for Extremal Graph
   Theory", arXiv:2601.12741 (v1), https://arxiv.org/abs/2601.12741. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FlagAlgebra.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Order.BooleanAlgebra.Defs
public import Papers.arxiv_2601_12741.Defs

import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Syntax, Semantics, and Fundamental Validities of Unlabelled Flag Algebra

This module formalizes the syntax and semantics of density expressions and assertions in
unlabelled flag algebra over limiting graphs $\Phi$, their ordered commutative $\mathbb{R}$-algebra
and Boolean algebra properties, fundamental graph-density validities (isomorphism invariance,
bounds in $[0, 1]$, partition of unity, upward decomposition, and multiplication elimination), and
symbolic formulations of asymptotic Turán and Ramsey multiplicity problems.

## Main declarations

* `Papers.arxiv_2601_12741.Expr`, `Papers.arxiv_2601_12741.Assn`: unlabelled density
  expressions and logical assertions with standard arithmetic and logical abbreviations.
* `Papers.arxiv_2601_12741.Expr.eval`, `Papers.arxiv_2601_12741.Assn.eval`,
  `Papers.arxiv_2601_12741.Assn.Valid`: denotational semantics on `LimitingGraph` and validity.
* `Papers.arxiv_2601_12741.ExprSemQuot`, `Papers.arxiv_2601_12741.AssnSemQuot`: semantic
  quotient carriers equipped with ordered commutative $\mathbb{R}$-algebra and Boolean algebra
  instances alongside explicit validity schemas.
* `Papers.arxiv_2601_12741.IsCompleteGraphSet`,
  `Papers.arxiv_2601_12741.exists_completeGraphSet`,
  `Papers.arxiv_2601_12741.completeGraphSetEquivFlagClass`,
  `Papers.arxiv_2601_12741.valid_sum_eq_one`,
  `Papers.arxiv_2601_12741.valid_graph_decomposition`,
  `Papers.arxiv_2601_12741.disjointPairDensity`,
  `Papers.arxiv_2601_12741.valid_one_eq_emptyNatGraph`,
  `Papers.arxiv_2601_12741.valid_mul_elimination`: complete graph sets and density identities.
* `Papers.arxiv_2601_12741.turanAssertion`, `Papers.arxiv_2601_12741.ramseyAssertion`:
  symbolic assertions for Turán-type and Ramsey multiplicity problems.

## Source correspondence

* `paper.tex`, lines 390–660 in
  `arXiv:2601.12741v1`: syntax/semantics (lines 397–478), ,
  , , ,
  , ,
  , and .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12741

open Filter SimpleGraph Topology

/-! ### 1. Syntax of density expressions and assertions -/

/-- Unlabelled density expressions $E$ built from pattern graphs $H \in \mathcal{G}$, real scalar
multiplication, constants $0$ and $1$, addition, and multiplication. -/
inductive Expr : Type where
  /-- Pattern graph atom $H \in \mathcal{G}$. -/
  | graph (H : NatGraph) : Expr
  /-- Real scalar multiple $r \cdot E$. -/
  | smul (r : ℝ) (E : Expr) : Expr
  /-- Additive constant $0$. -/
  | zero : Expr
  /-- Sum $E_1 + E_2$ of density expressions. -/
  | add (E₁ E₂ : Expr) : Expr
  /-- Multiplicative constant $1$. -/
  | one : Expr
  /-- Product $E_1 \cdot E_2$ of density expressions. -/
  | mul (E₁ E₂ : Expr) : Expr

/-- Syntactic negation $-E \coloneqq (-1) \cdot E$. -/
def Expr.neg (E : Expr) : Expr := Expr.smul (-1) E
lemma Expr.neg_def (E : Expr) : E.neg = Expr.smul (-1) E := by rfl

/-- Syntactic difference $E_1 - E_2 \coloneqq E_1 + (-E_2)$. -/
def Expr.sub (E₁ E₂ : Expr) : Expr := Expr.add E₁ E₂.neg
lemma Expr.sub_def (E₁ E₂ : Expr) : E₁.sub E₂ = Expr.add E₁ E₂.neg := by rfl

/-- Syntactic constant $r \cdot 1$ associated to $r \in \mathbb{R}$. -/
def Expr.const (r : ℝ) : Expr := Expr.smul r Expr.one
lemma Expr.const_def (r : ℝ) : Expr.const r = Expr.smul r Expr.one := by rfl

/-- Finite syntactic sum $\sum_{i \in s} f(i)$ of density expressions. -/
noncomputable def Expr.finsetSum {ι : Type*} (s : Finset ι) (f : ι → Expr) : Expr :=
  (s.toList.map f).foldr Expr.add Expr.zero
lemma Expr.finsetSum_def {ι : Type*} (s : Finset ι) (f : ι → Expr) :
    Expr.finsetSum s f = (s.toList.map f).foldr Expr.add Expr.zero := by rfl

/-- Logical assertions $A$ built from Boolean constants, order comparisons $E_1 \geq E_2$,
negation, and disjunction. -/
inductive Assn : Type where
  /-- Logical falsehood constant. -/
  | false : Assn
  /-- Logical truth constant. -/
  | true : Assn
  /-- Inequality assertion $E_1 \geq E_2$. -/
  | ge (E₁ E₂ : Expr) : Assn
  /-- Logical negation $\neg A$. -/
  | not (A : Assn) : Assn
  /-- Logical disjunction $A_1 \lor A_2$. -/
  | or (A₁ A₂ : Assn) : Assn

/-- Syntactic conjunction $A_1 \land A_2 \coloneqq \neg(\neg A_1 \lor \neg A_2)$. -/
def Assn.and (A₁ A₂ : Assn) : Assn := Assn.not (Assn.or A₁.not A₂.not)
lemma Assn.and_def (A₁ A₂ : Assn) : A₁.and A₂ = Assn.not (Assn.or A₁.not A₂.not) := by rfl

/-- Syntactic implication $(A_1 \implies A_2) \coloneqq \neg A_1 \lor A_2$. -/
def Assn.imp (A₁ A₂ : Assn) : Assn := Assn.or A₁.not A₂
lemma Assn.imp_def (A₁ A₂ : Assn) : A₁.imp A₂ = Assn.or A₁.not A₂ := by rfl

/-- Syntactic bi-implication $(A_1 \iff A_2) \coloneqq (A_1 \implies A_2) \land (A_2 \implies A_1)$.
-/
def Assn.iff (A₁ A₂ : Assn) : Assn := Assn.and (A₁.imp A₂) (A₂.imp A₁)
lemma Assn.iff_def (A₁ A₂ : Assn) : A₁.iff A₂ = Assn.and (A₁.imp A₂) (A₂.imp A₁) := by rfl

/-- Syntactic equality $(E_1 = E_2) \coloneqq (E_1 \geq E_2) \land (E_2 \geq E_1)$. -/
def Assn.eq (E₁ E₂ : Expr) : Assn := Assn.and (Assn.ge E₁ E₂) (Assn.ge E₂ E₁)
lemma Assn.eq_def (E₁ E₂ : Expr) : Assn.eq E₁ E₂ = Assn.and (Assn.ge E₁ E₂) (Assn.ge E₂ E₁) := by
  rfl

/-- Syntactic strict inequality $(E_1 < E_2) \coloneqq \neg(E_1 \geq E_2)$. -/
def Assn.lt (E₁ E₂ : Expr) : Assn := Assn.not (Assn.ge E₁ E₂)
lemma Assn.lt_def (E₁ E₂ : Expr) : Assn.lt E₁ E₂ = Assn.not (Assn.ge E₁ E₂) := by rfl

/-- Syntactic inequality $(E_1 \leq E_2) \coloneqq (E_2 \geq E_1)$. -/
def Assn.le (E₁ E₂ : Expr) : Assn := Assn.ge E₂ E₁
lemma Assn.le_def (E₁ E₂ : Expr) : Assn.le E₁ E₂ = Assn.ge E₂ E₁ := by rfl

/-- Syntactic strict inequality $(E_1 > E_2) \coloneqq (E_2 < E_1)$. -/
def Assn.gt (E₁ E₂ : Expr) : Assn := Assn.lt E₂ E₁
lemma Assn.gt_def (E₁ E₂ : Expr) : Assn.gt E₁ E₂ = Assn.lt E₂ E₁ := by rfl

/-- Finite syntactic conjunction $\bigwedge_{i \in s} f(i)$. -/
noncomputable def Assn.finsetAnd {ι : Type*} (s : Finset ι) (f : ι → Assn) : Assn :=
  (s.toList.map f).foldr Assn.and Assn.true
lemma Assn.finsetAnd_def {ι : Type*} (s : Finset ι) (f : ι → Assn) :
    Assn.finsetAnd s f = (s.toList.map f).foldr Assn.and Assn.true := by rfl

/-! ### 2. Denotational semantics and validity -/

/-- Denotational semantics $\llbracket E \rrbracket : \Phi \to \mathbb{R}$ on limiting graphs. -/
def Expr.eval : Expr → LimitingGraph → ℝ
  | .graph H, φ => φ H
  | .smul r E, φ => r * E.eval φ
  | .zero, _ => 0
  | .add E₁ E₂, φ => E₁.eval φ + E₂.eval φ
  | .one, _ => 1
  | .mul E₁ E₂, φ => E₁.eval φ * E₂.eval φ

@[simp] lemma Expr.eval_graph (H : NatGraph) (φ : LimitingGraph) :
    (Expr.graph H).eval φ = φ H := by rfl
@[simp] lemma Expr.eval_smul (r : ℝ) (E : Expr) (φ : LimitingGraph) :
    (Expr.smul r E).eval φ = r * E.eval φ := by rfl
@[simp] lemma Expr.eval_zero (φ : LimitingGraph) : Expr.zero.eval φ = 0 := by rfl
@[simp] lemma Expr.eval_add (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (E₁.add E₂).eval φ = E₁.eval φ + E₂.eval φ := by rfl
@[simp] lemma Expr.eval_one (φ : LimitingGraph) : Expr.one.eval φ = 1 := by rfl
@[simp] lemma Expr.eval_mul (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (E₁.mul E₂).eval φ = E₁.eval φ * E₂.eval φ := by rfl
@[simp] lemma Expr.eval_neg (E : Expr) (φ : LimitingGraph) : E.neg.eval φ = -E.eval φ := by
  simp [Expr.neg_def]
@[simp] lemma Expr.eval_sub (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (E₁.sub E₂).eval φ = E₁.eval φ - E₂.eval φ := by simp [Expr.sub_def, sub_eq_add_neg]
@[simp] lemma Expr.eval_const (r : ℝ) (φ : LimitingGraph) : (Expr.const r).eval φ = r := by
  simp [Expr.const_def]

private lemma eval_foldr_add (l : List Expr) (φ : LimitingGraph) :
    (l.foldr Expr.add Expr.zero).eval φ = (l.map fun E ↦ E.eval φ).sum := by
  induction l with | nil => rfl | cons E tl ih => simp [ih]

/-- Evaluating a finite syntactic sum agrees with `Finset.sum` of evaluations. -/
@[simp] theorem Expr.eval_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Expr) (φ : LimitingGraph) :
    (Expr.finsetSum s f).eval φ = ∑ i ∈ s, (f i).eval φ := by
  rw [Expr.finsetSum_def, eval_foldr_add, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe,
    Finset.coe_toList]; rfl

/-- Denotational semantics $\llbracket A \rrbracket : \Phi \to \mathbb{B}$ on limiting graphs. -/
noncomputable def Assn.eval : Assn → LimitingGraph → Bool
  | .false, _ => Bool.false
  | .true, _ => Bool.true
  | .ge E₁ E₂, φ => by classical exact decide (E₂.eval φ ≤ E₁.eval φ)
  | .not A, φ => !A.eval φ
  | .or A₁ A₂, φ => A₁.eval φ || A₂.eval φ

@[simp] lemma Assn.eval_false (φ : LimitingGraph) : Assn.false.eval φ = Bool.false := by rfl
@[simp] lemma Assn.eval_true (φ : LimitingGraph) : Assn.true.eval φ = Bool.true := by rfl
@[simp] lemma Assn.eval_not (A : Assn) (φ : LimitingGraph) : A.not.eval φ = !A.eval φ := by rfl
@[simp] lemma Assn.eval_or (A₁ A₂ : Assn) (φ : LimitingGraph) :
    (A₁.or A₂).eval φ = (A₁.eval φ || A₂.eval φ) := by rfl
@[simp] lemma Assn.eval_ge_eq_true (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (Assn.ge E₁ E₂).eval φ = Bool.true ↔ E₂.eval φ ≤ E₁.eval φ := by
  classical change decide (E₂.eval φ ≤ E₁.eval φ) = Bool.true ↔ _; simp
@[simp] lemma Assn.eval_ge_eq_false (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (Assn.ge E₁ E₂).eval φ = Bool.false ↔ E₁.eval φ < E₂.eval φ := by
  classical change decide (E₂.eval φ ≤ E₁.eval φ) = Bool.false ↔ _; simp
@[simp] lemma Assn.eval_and (A₁ A₂ : Assn) (φ : LimitingGraph) :
    (A₁.and A₂).eval φ = (A₁.eval φ && A₂.eval φ) := by
  rw [Assn.and_def, Assn.eval_not, Assn.eval_or, Assn.eval_not, Assn.eval_not]
  cases A₁.eval φ <;> cases A₂.eval φ <;> rfl
@[simp] lemma Assn.eval_imp (A₁ A₂ : Assn) (φ : LimitingGraph) :
    (A₁.imp A₂).eval φ = (!A₁.eval φ || A₂.eval φ) := by
  rw [Assn.imp_def, Assn.eval_or, Assn.eval_not]
@[simp] lemma Assn.eval_iff (A₁ A₂ : Assn) (φ : LimitingGraph) :
    (A₁.iff A₂).eval φ = (A₁.eval φ == A₂.eval φ) := by
  rw [Assn.iff_def, Assn.eval_and, Assn.eval_imp, Assn.eval_imp]
  cases A₁.eval φ <;> cases A₂.eval φ <;> rfl
@[simp] lemma Assn.eval_eq_eq_true (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (Assn.eq E₁ E₂).eval φ = Bool.true ↔ E₁.eval φ = E₂.eval φ := by
  rw [Assn.eq_def, Assn.eval_and, Bool.and_eq_true, Assn.eval_ge_eq_true, Assn.eval_ge_eq_true,
    le_antisymm_iff, and_comm]
@[simp] lemma Assn.eval_eq_eq_false (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (Assn.eq E₁ E₂).eval φ = Bool.false ↔ E₁.eval φ ≠ E₂.eval φ := by
  rw [← Bool.not_eq_true, Assn.eval_eq_eq_true]
@[simp] lemma Assn.eval_lt_eq_true (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (Assn.lt E₁ E₂).eval φ = Bool.true ↔ E₁.eval φ < E₂.eval φ := by simp [Assn.lt_def]
@[simp] lemma Assn.eval_lt_eq_false (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (Assn.lt E₁ E₂).eval φ = Bool.false ↔ E₂.eval φ ≤ E₁.eval φ := by simp [Assn.lt_def]
@[simp] lemma Assn.eval_le_eq_true (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (Assn.le E₁ E₂).eval φ = Bool.true ↔ E₁.eval φ ≤ E₂.eval φ := by simp [Assn.le_def]
@[simp] lemma Assn.eval_le_eq_false (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (Assn.le E₁ E₂).eval φ = Bool.false ↔ E₂.eval φ < E₁.eval φ := by simp [Assn.le_def]
@[simp] lemma Assn.eval_gt_eq_true (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (Assn.gt E₁ E₂).eval φ = Bool.true ↔ E₂.eval φ < E₁.eval φ := by simp [Assn.gt_def]
@[simp] lemma Assn.eval_gt_eq_false (E₁ E₂ : Expr) (φ : LimitingGraph) :
    (Assn.gt E₁ E₂).eval φ = Bool.false ↔ E₁.eval φ ≤ E₂.eval φ := by simp [Assn.gt_def]

private lemma eval_foldr_and_eq_true (l : List Assn) (φ : LimitingGraph) :
    (l.foldr Assn.and Assn.true).eval φ = Bool.true ↔ ∀ A ∈ l, A.eval φ = Bool.true := by
  induction l with | nil => simp | cons A tl ih => simp [ih]

@[simp] lemma Assn.eval_finsetAnd_eq_true {ι : Type*} (s : Finset ι) (f : ι → Assn)
    (φ : LimitingGraph) :
    (Assn.finsetAnd s f).eval φ = Bool.true ↔ ∀ i ∈ s, (f i).eval φ = Bool.true := by
  rw [Assn.finsetAnd_def, eval_foldr_and_eq_true]; simp
@[simp] lemma Assn.eval_finsetAnd_eq_false {ι : Type*} (s : Finset ι) (f : ι → Assn)
    (φ : LimitingGraph) :
    (Assn.finsetAnd s f).eval φ = Bool.false ↔ ∃ i ∈ s, (f i).eval φ = Bool.false := by
  rw [← Bool.not_eq_true, Assn.eval_finsetAnd_eq_true]; push Not; simp

/-- An assertion $A$ is valid if $\llbracket A \rrbracket \phi = \mathrm{true}$ for all
$\phi \in \Phi$. -/
def Assn.Valid (A : Assn) : Prop := ∀ φ : LimitingGraph, A.eval φ = Bool.true
lemma Assn.valid_def (A : Assn) : A.Valid ↔ ∀ φ : LimitingGraph, A.eval φ = Bool.true := by rfl

@[simp] lemma valid_true : Assn.true.Valid := fun _ ↦ Assn.eval_true _
@[simp] lemma not_valid_false : ¬ Assn.false.Valid :=
  fun h ↦ Bool.false_ne_true ((Assn.eval_false default).symm.trans (h default))
@[simp] lemma valid_ge_iff (E₁ E₂ : Expr) :
    (Assn.ge E₁ E₂).Valid ↔ ∀ φ : LimitingGraph, E₂.eval φ ≤ E₁.eval φ := by
  rw [Assn.valid_def]; exact forall_congr' fun φ ↦ Assn.eval_ge_eq_true E₁ E₂ φ
@[simp] lemma valid_le_iff (E₁ E₂ : Expr) :
    (Assn.le E₁ E₂).Valid ↔ ∀ φ : LimitingGraph, E₁.eval φ ≤ E₂.eval φ := by
  rw [Assn.valid_def]; exact forall_congr' fun φ ↦ Assn.eval_le_eq_true E₁ E₂ φ
@[simp] lemma valid_eq_iff (E₁ E₂ : Expr) :
    (Assn.eq E₁ E₂).Valid ↔ ∀ φ : LimitingGraph, E₁.eval φ = E₂.eval φ := by
  rw [Assn.valid_def]; exact forall_congr' fun φ ↦ Assn.eval_eq_eq_true E₁ E₂ φ
@[simp] lemma valid_lt_iff (E₁ E₂ : Expr) :
    (Assn.lt E₁ E₂).Valid ↔ ∀ φ : LimitingGraph, E₁.eval φ < E₂.eval φ := by
  rw [Assn.valid_def]; exact forall_congr' fun φ ↦ Assn.eval_lt_eq_true E₁ E₂ φ
@[simp] lemma valid_gt_iff (E₁ E₂ : Expr) :
    (Assn.gt E₁ E₂).Valid ↔ ∀ φ : LimitingGraph, E₂.eval φ < E₁.eval φ := by
  rw [Assn.valid_def]; exact forall_congr' fun φ ↦ Assn.eval_gt_eq_true E₁ E₂ φ
@[simp] lemma valid_and_iff (A₁ A₂ : Assn) : (A₁.and A₂).Valid ↔ A₁.Valid ∧ A₂.Valid := by
  simp only [Assn.valid_def, Assn.eval_and, Bool.and_eq_true]; exact forall_and
@[simp] lemma valid_or_iff (A₁ A₂ : Assn) :
    (A₁.or A₂).Valid ↔ ∀ φ : LimitingGraph, A₁.eval φ = true ∨ A₂.eval φ = true := by
  rw [Assn.valid_def]; exact forall_congr' fun φ ↦ by simp
@[simp] lemma valid_imp_iff (A₁ A₂ : Assn) :
    (A₁.imp A₂).Valid ↔ ∀ φ : LimitingGraph, A₁.eval φ = true → A₂.eval φ = true := by
  rw [Assn.valid_def]; refine forall_congr' fun φ ↦ ?_; rw [Assn.eval_imp]; cases A₁.eval φ <;> simp
@[simp] lemma valid_iff_iff (A₁ A₂ : Assn) :
    (A₁.iff A₂).Valid ↔ ∀ φ : LimitingGraph, A₁.eval φ = A₂.eval φ := by
  rw [Assn.valid_def]; exact forall_congr' fun φ ↦ by simp
@[simp] lemma valid_finsetAnd_iff {ι : Type*} (s : Finset ι) (f : ι → Assn) :
    (Assn.finsetAnd s f).Valid ↔ ∀ i ∈ s, (f i).Valid := by
  simp only [Assn.valid_def, Assn.eval_finsetAnd_eq_true]
  exact ⟨fun h i hi φ ↦ h φ i hi, fun h φ i hi ↦ h i hi φ⟩

/-- Illustrative polynomial identity valid in flag algebra:
$(H_1 \cdot (H_3 + H_2) + (4 \cdot H_3) \cdot H_1) = (H_1 \cdot H_2 + 5 \cdot (H_1 \cdot H_3))$. -/
theorem valid_example_algebraic_eq (H₁ H₂ H₃ : NatGraph) :
    (Assn.eq
      (Expr.add (Expr.mul (Expr.graph H₁) (Expr.add (Expr.graph H₃) (Expr.graph H₂)))
        (Expr.mul (Expr.smul 4 (Expr.graph H₃)) (Expr.graph H₁)))
      (Expr.add (Expr.mul (Expr.graph H₁) (Expr.graph H₂))
        (Expr.smul 5 (Expr.mul (Expr.graph H₁) (Expr.graph H₃))))).Valid := by
  rw [valid_eq_iff]; intro φ; simp only [Expr.eval_add, Expr.eval_mul, Expr.eval_graph,
    Expr.eval_smul]; ring

/-- Illustrative linear-arithmetic implication valid in flag algebra:
$((H_1 + H_2 \geq 0) \land (0 \geq H_2 - H_3)) \implies H_1 + H_3 \geq 0$. -/
theorem valid_example_linear_imp (H₁ H₂ H₃ : NatGraph) :
    (Assn.imp
      (Assn.and (Assn.ge (Expr.add (Expr.graph H₁) (Expr.graph H₂)) Expr.zero)
        (Assn.ge Expr.zero (Expr.sub (Expr.graph H₂) (Expr.graph H₃))))
      (Assn.ge (Expr.add (Expr.graph H₁) (Expr.graph H₃)) Expr.zero)).Valid := by
  rw [valid_imp_iff]; intro φ h; simp only [Assn.eval_and, Bool.and_eq_true, Assn.eval_ge_eq_true,
    Expr.eval_zero, Expr.eval_add, Expr.eval_graph, Expr.eval_sub] at h ⊢; linarith

/-! ### 3. Ordered commutative algebra and Boolean algebra rules -/

/-- Associativity of addition for density expressions. -/
theorem valid_add_assoc (E₁ E₂ E₃ : Expr) :
    (Assn.eq ((E₁.add E₂).add E₃) (E₁.add (E₂.add E₃))).Valid := by simp [add_assoc]
/-- Commutativity of addition for density expressions. -/
theorem valid_add_comm (E₁ E₂ : Expr) : (Assn.eq (E₁.add E₂) (E₂.add E₁)).Valid := by
  simp [add_comm]
/-- Left additive identity for density expressions. -/
theorem valid_zero_add (E : Expr) : (Assn.eq (Expr.zero.add E) E).Valid := by simp
/-- Right additive identity for density expressions. -/
theorem valid_add_zero (E : Expr) : (Assn.eq (E.add Expr.zero) E).Valid := by simp
/-- Left additive inverse for density expressions. -/
theorem valid_neg_add (E : Expr) : (Assn.eq (E.neg.add E) Expr.zero).Valid := by simp
/-- Right additive inverse for density expressions. -/
theorem valid_add_neg (E : Expr) : (Assn.eq (E.add E.neg) Expr.zero).Valid := by simp
/-- Associativity of multiplication for density expressions. -/
theorem valid_mul_assoc (E₁ E₂ E₃ : Expr) :
    (Assn.eq ((E₁.mul E₂).mul E₃) (E₁.mul (E₂.mul E₃))).Valid := by simp [mul_assoc]
/-- Commutativity of multiplication for density expressions. -/
theorem valid_mul_comm (E₁ E₂ : Expr) : (Assn.eq (E₁.mul E₂) (E₂.mul E₁)).Valid := by
  simp [mul_comm]
/-- Left multiplicative identity for density expressions. -/
theorem valid_one_mul (E : Expr) : (Assn.eq (Expr.one.mul E) E).Valid := by simp
/-- Right multiplicative identity for density expressions. -/
theorem valid_mul_one (E : Expr) : (Assn.eq (E.mul Expr.one) E).Valid := by simp
/-- Left distributivity of multiplication over addition for density expressions. -/
theorem valid_left_distrib (E₁ E₂ E₃ : Expr) :
    (Assn.eq (E₁.mul (E₂.add E₃)) ((E₁.mul E₂).add (E₁.mul E₃))).Valid := by simp [mul_add]
/-- Right distributivity of multiplication over addition for density expressions. -/
theorem valid_right_distrib (E₁ E₂ E₃ : Expr) :
    (Assn.eq ((E₁.add E₂).mul E₃) ((E₁.mul E₃).add (E₂.mul E₃))).Valid := by simp [add_mul]
/-- Unital scalar multiplication for density expressions. -/
theorem valid_one_smul (E : Expr) : (Assn.eq (Expr.smul 1 E) E).Valid := by simp
/-- Associativity of real scalar multiplication for density expressions. -/
theorem valid_mul_smul (r s : ℝ) (E : Expr) :
    (Assn.eq (Expr.smul (r * s) E) (Expr.smul r (Expr.smul s E))).Valid := by simp [mul_assoc]
/-- Distributivity of scalar multiplication over expression addition. -/
theorem valid_smul_add (r : ℝ) (E₁ E₂ : Expr) :
    (Assn.eq (Expr.smul r (E₁.add E₂)) ((Expr.smul r E₁).add (Expr.smul r E₂))).Valid := by
  simp [mul_add]
/-- Distributivity of scalar addition over scalar multiplication. -/
theorem valid_add_smul (r s : ℝ) (E : Expr) :
    (Assn.eq (Expr.smul (r + s) E) ((Expr.smul r E).add (Expr.smul s E))).Valid := by
  simp [add_mul]
/-- Zero scalar multiplication for density expressions. -/
theorem valid_zero_smul (E : Expr) : (Assn.eq (Expr.smul 0 E) Expr.zero).Valid := by simp
/-- Scalar multiplication of the zero density expression. -/
theorem valid_smul_zero (r : ℝ) : (Assn.eq (Expr.smul r Expr.zero) Expr.zero).Valid := by simp
/-- Left algebra compatibility $(r \cdot E_1) \cdot E_2 = r \cdot (E_1 \cdot E_2)$. -/
theorem valid_smul_mul_assoc (r : ℝ) (E₁ E₂ : Expr) :
    (Assn.eq ((Expr.smul r E₁).mul E₂) (Expr.smul r (E₁.mul E₂))).Valid := by simp [mul_assoc]
/-- Right algebra compatibility $E_1 \cdot (r \cdot E_2) = r \cdot (E_1 \cdot E_2)$. -/
theorem valid_mul_smul_comm (r : ℝ) (E₁ E₂ : Expr) :
    (Assn.eq (E₁.mul (Expr.smul r E₂)) (Expr.smul r (E₁.mul E₂))).Valid := by
  simp [mul_left_comm]
/-- Reflexivity of $\geq$ on density expressions. -/
theorem valid_ge_refl (E : Expr) : (Assn.ge E E).Valid := by simp
/-- Antisymmetry of $\geq$ on density expressions. -/
theorem valid_ge_antisymm (E₁ E₂ : Expr) :
    (Assn.imp (Assn.and (Assn.ge E₁ E₂) (Assn.ge E₂ E₁)) (Assn.eq E₁ E₂)).Valid := by
  rw [valid_imp_iff]; intro φ; rw [Assn.eval_and, Bool.and_eq_true, Assn.eval_ge_eq_true,
    Assn.eval_ge_eq_true, Assn.eval_eq_eq_true]; exact fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁
/-- Transitivity of $\geq$ on density expressions. -/
theorem valid_ge_trans (E₁ E₂ E₃ : Expr) :
    (Assn.imp (Assn.and (Assn.ge E₁ E₂) (Assn.ge E₂ E₃)) (Assn.ge E₁ E₃)).Valid := by
  rw [valid_imp_iff]; intro φ; simp only [Assn.eval_and, Bool.and_eq_true, Assn.eval_ge_eq_true,
    and_imp]; exact fun h₁₂ h₂₃ ↦ h₂₃.trans h₁₂
/-- Totality of $\geq$ on density expressions. -/
theorem valid_ge_total (E₁ E₂ : Expr) : (Assn.or (Assn.ge E₁ E₂) (Assn.ge E₂ E₁)).Valid := by
  rw [valid_or_iff]; intro φ; simp only [Assn.eval_ge_eq_true]; exact le_total _ _
/-- Translation invariance of $\geq$ under addition of density expressions. -/
theorem valid_add_ge_add_right (E₁ E₂ E₃ : Expr) :
    (Assn.imp (Assn.ge E₁ E₂) (Assn.ge (E₁.add E₃) (E₂.add E₃))).Valid := by
  rw [valid_imp_iff]; intro φ; simp only [Assn.eval_ge_eq_true, Expr.eval_add]
  exact fun h ↦ add_le_add_left h _
/-- Non-negativity of the product of non-negative density expressions. -/
theorem valid_mul_nonneg (E₁ E₂ : Expr) :
    (Assn.imp (Assn.and (Assn.ge E₁ Expr.zero) (Assn.ge E₂ Expr.zero))
      (Assn.ge (E₁.mul E₂) Expr.zero)).Valid := by
  rw [valid_imp_iff]; intro φ; simp only [Assn.eval_and, Bool.and_eq_true, Assn.eval_ge_eq_true,
    Expr.eval_zero, Expr.eval_mul, and_imp]; exact mul_nonneg
/-- Preservation of non-negativity under multiplication by a non-negative real scalar. -/
theorem valid_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (E : Expr) :
    (Assn.imp (Assn.ge E Expr.zero) (Assn.ge (Expr.smul r E) Expr.zero)).Valid := by
  rw [valid_imp_iff]; intro φ; simp only [Assn.eval_ge_eq_true, Expr.eval_zero, Expr.eval_smul]
  exact mul_nonneg hr
/-- Every squared density expression $E \cdot E$ is non-negative. -/
theorem valid_mul_self_nonneg (E : Expr) : (Assn.ge (E.mul E) Expr.zero).Valid := by
  rw [valid_ge_iff]; intro φ; simp only [Expr.eval_zero, Expr.eval_mul]
  exact mul_self_nonneg (E.eval φ)

/-- Associativity of disjunction on assertions. -/
theorem valid_or_assoc (A₁ A₂ A₃ : Assn) :
    (Assn.iff ((A₁.or A₂).or A₃) (A₁.or (A₂.or A₃))).Valid := by simp [Bool.or_assoc]
/-- Associativity of conjunction on assertions. -/
theorem valid_and_assoc (A₁ A₂ A₃ : Assn) :
    (Assn.iff ((A₁.and A₂).and A₃) (A₁.and (A₂.and A₃))).Valid := by simp [Bool.and_assoc]
/-- Commutativity of disjunction on assertions. -/
theorem valid_or_comm (A₁ A₂ : Assn) : (Assn.iff (A₁.or A₂) (A₂.or A₁)).Valid := by
  simp [Bool.or_comm]
/-- Commutativity of conjunction on assertions. -/
theorem valid_and_comm (A₁ A₂ : Assn) : (Assn.iff (A₁.and A₂) (A₂.and A₁)).Valid := by
  simp [Bool.and_comm]
/-- Distributivity of conjunction over disjunction on assertions. -/
theorem valid_and_or_distrib_left (A₁ A₂ A₃ : Assn) :
    (Assn.iff (A₁.and (A₂.or A₃)) ((A₁.and A₂).or (A₁.and A₃))).Valid := by
  rw [valid_iff_iff]; intro φ; simp only [Assn.eval_and, Assn.eval_or]
  cases A₁.eval φ <;> cases A₂.eval φ <;> cases A₃.eval φ <;> rfl
/-- Distributivity of disjunction over conjunction on assertions. -/
theorem valid_or_and_distrib_left (A₁ A₂ A₃ : Assn) :
    (Assn.iff (A₁.or (A₂.and A₃)) ((A₁.or A₂).and (A₁.or A₃))).Valid := by
  rw [valid_iff_iff]; intro φ; simp only [Assn.eval_or, Assn.eval_and]
  cases A₁.eval φ <;> cases A₂.eval φ <;> cases A₃.eval φ <;> rfl
/-- Disjunction identity rule $A \lor \mathrm{false} \iff A$. -/
theorem valid_or_false (A : Assn) : (Assn.iff (A.or Assn.false) A).Valid := by simp
/-- Conjunction identity rule $A \land \mathrm{true} \iff A$. -/
theorem valid_and_true (A : Assn) : (Assn.iff (A.and Assn.true) A).Valid := by simp
/-- Law of excluded middle $A \lor \neg A$ on assertions. -/
theorem valid_or_not (A : Assn) : (A.or A.not).Valid := by
  rw [valid_or_iff]; intro φ; rw [Assn.eval_not]; cases A.eval φ <;> simp
/-- Law of non-contradiction $(A \land \neg A) \iff \mathrm{false}$ on assertions. -/
theorem valid_and_not (A : Assn) : (Assn.iff (A.and A.not) Assn.false).Valid := by
  rw [valid_iff_iff]; intro φ; rw [Assn.eval_and, Assn.eval_not, Assn.eval_false]
  cases A.eval φ <;> rfl
/-- De Morgan law $\neg(A_1 \land A_2) \iff (\neg A_1 \lor \neg A_2)$. -/
theorem valid_not_and (A₁ A₂ : Assn) :
    (Assn.iff (A₁.and A₂).not (A₁.not.or A₂.not)).Valid := by
  rw [valid_iff_iff]; intro φ; simp only [Assn.eval_not, Assn.eval_and, Assn.eval_or]
  cases A₁.eval φ <;> cases A₂.eval φ <;> rfl
/-- De Morgan law $\neg(A_1 \lor A_2) \iff (\neg A_1 \land \neg A_2)$. -/
theorem valid_not_or (A₁ A₂ : Assn) :
    (Assn.iff (A₁.or A₂).not (A₁.not.and A₂.not)).Valid := by
  rw [valid_iff_iff]; intro φ; simp only [Assn.eval_not, Assn.eval_or, Assn.eval_and]
  cases A₁.eval φ <;> cases A₂.eval φ <;> rfl
/-- Double negation elimination $\neg \neg A \iff A$ on assertions. -/
theorem valid_not_not (A : Assn) : (Assn.iff A.not.not A).Valid := by simp
/-- Modus ponens for valid assertions in flag algebra. -/
theorem valid_modus_ponens {A₁ A₂ : Assn} (h₁ : A₁.Valid) (h₁₂ : (A₁.imp A₂).Valid) :
    A₂.Valid := fun φ ↦ (valid_imp_iff A₁ A₂).mp h₁₂ φ (h₁ φ)

/-- Semantic equivalence setoid on density expressions modulo pointwise equality on $\Phi$. -/
@[expose] def Expr.semSetoid : Setoid Expr where
  r E₁ E₂ := ∀ φ : LimitingGraph, E₁.eval φ = E₂.eval φ
  iseqv := ⟨fun _ _ ↦ rfl, fun h φ ↦ (h φ).symm, fun h₁ h₂ φ ↦ (h₁ φ).trans (h₂ φ)⟩

/-- Semantic quotient algebra of density expressions modulo pointwise equality on $\Phi$. -/
@[expose] def ExprSemQuot : Type := Quotient Expr.semSetoid

/-- Quotient projection from `Expr` to `ExprSemQuot`. -/
@[expose] def ExprSemQuot.mk (E : Expr) : ExprSemQuot := Quotient.mk Expr.semSetoid E

/-- Evaluation map embedding `ExprSemQuot` into $\Phi \to \mathbb{R}$. -/
@[expose] def ExprSemQuot.eval (x : ExprSemQuot) : LimitingGraph → ℝ :=
  Quotient.liftOn x Expr.eval fun _ _ h ↦ funext h

lemma ExprSemQuot.eval_injective : Function.Injective ExprSemQuot.eval := fun x y h ↦
  Quotient.inductionOn₂ x y (fun _ _ hEq ↦ Quotient.sound fun φ ↦ congrFun hEq φ) h

/-- Additive zero element on `ExprSemQuot`. -/
instance instZeroExprSemQuot : Zero ExprSemQuot := ⟨ExprSemQuot.mk Expr.zero⟩
/-- Multiplicative unit element on `ExprSemQuot`. -/
instance instOneExprSemQuot : One ExprSemQuot := ⟨ExprSemQuot.mk Expr.one⟩
/-- Addition on `ExprSemQuot`. -/
instance instAddExprSemQuot : Add ExprSemQuot where
  add x y := Quotient.liftOn₂ x y (fun E₁ E₂ : Expr ↦ ExprSemQuot.mk (E₁.add E₂))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound fun φ ↦ by simp [h₁ φ, h₂ φ]
/-- Negation on `ExprSemQuot`. -/
instance instNegExprSemQuot : Neg ExprSemQuot where
  neg x := Quotient.liftOn x (fun E : Expr ↦ ExprSemQuot.mk E.neg)
    fun _ _ h ↦ Quotient.sound fun φ ↦ by simp [h φ]
/-- Subtraction on `ExprSemQuot`. -/
instance instSubExprSemQuot : Sub ExprSemQuot where
  sub x y := Quotient.liftOn₂ x y (fun E₁ E₂ : Expr ↦ ExprSemQuot.mk (E₁.sub E₂))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound fun φ ↦ by simp [h₁ φ, h₂ φ]
/-- Multiplication on `ExprSemQuot`. -/
instance instMulExprSemQuot : Mul ExprSemQuot where
  mul x y := Quotient.liftOn₂ x y (fun E₁ E₂ : Expr ↦ ExprSemQuot.mk (E₁.mul E₂))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound fun φ ↦ by simp [h₁ φ, h₂ φ]
/-- Real scalar multiplication on `ExprSemQuot`. -/
instance instSMulRealExprSemQuot : SMul ℝ ExprSemQuot where
  smul r x := Quotient.liftOn x (fun E : Expr ↦ ExprSemQuot.mk (Expr.smul r E))
    fun _ _ h ↦ Quotient.sound fun φ ↦ by simp [h φ]

@[simp] private lemma exprSemQuot_eval_zero (φ : LimitingGraph) :
    ExprSemQuot.eval 0 φ = 0 := by rfl
@[simp] private lemma exprSemQuot_eval_one (φ : LimitingGraph) :
    ExprSemQuot.eval 1 φ = 1 := by rfl
@[simp] private lemma exprSemQuot_eval_add (x y : ExprSemQuot) (φ : LimitingGraph) :
    ExprSemQuot.eval (x + y) φ = ExprSemQuot.eval x φ + ExprSemQuot.eval y φ :=
  Quotient.inductionOn₂ x y fun _ _ ↦ by rfl
@[simp] private lemma exprSemQuot_eval_neg (x : ExprSemQuot) (φ : LimitingGraph) :
    ExprSemQuot.eval (-x) φ = -ExprSemQuot.eval x φ :=
  Quotient.inductionOn x fun E ↦ Expr.eval_neg E φ
@[simp] private lemma exprSemQuot_eval_sub (x y : ExprSemQuot) (φ : LimitingGraph) :
    ExprSemQuot.eval (x - y) φ = ExprSemQuot.eval x φ - ExprSemQuot.eval y φ :=
  Quotient.inductionOn₂ x y fun E₁ E₂ ↦ Expr.eval_sub E₁ E₂ φ
@[simp] private lemma exprSemQuot_eval_mul (x y : ExprSemQuot) (φ : LimitingGraph) :
    ExprSemQuot.eval (x * y) φ = ExprSemQuot.eval x φ * ExprSemQuot.eval y φ :=
  Quotient.inductionOn₂ x y fun _ _ ↦ by rfl
@[simp] private lemma exprSemQuot_eval_smul (r : ℝ) (x : ExprSemQuot) (φ : LimitingGraph) :
    ExprSemQuot.eval (r • x) φ = r * ExprSemQuot.eval x φ :=
  Quotient.inductionOn x fun _ ↦ by rfl

/-- Commutative ring structure on semantic equivalence classes of density expressions. -/
instance instCommRingExprSemQuot : CommRing ExprSemQuot where
  add_assoc _ _ _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp [add_assoc]
  zero_add _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp
  add_zero _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp
  add_comm _ _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp [add_comm]
  neg_add_cancel _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp
  sub_eq_add_neg _ _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp [sub_eq_add_neg]
  mul_assoc _ _ _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp [mul_assoc]
  one_mul _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp
  mul_one _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp
  mul_comm _ _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp [mul_comm]
  left_distrib _ _ _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp [mul_add]
  right_distrib _ _ _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp [add_mul]
  zero_mul _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp
  mul_zero _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- $\mathbb{R}$-module structure on `ExprSemQuot`. -/
instance instModuleRealExprSemQuot : Module ℝ ExprSemQuot where
  one_smul _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp
  mul_smul _ _ _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp
  smul_add _ _ _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp [mul_add]
  add_smul _ _ _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp [add_mul]
  zero_smul _ := ExprSemQuot.eval_injective <| funext fun _ ↦ by simp

/-- Commutative $\mathbb{R}$-algebra structure on `ExprSemQuot`. -/
instance instAlgebraRealExprSemQuot : Algebra ℝ ExprSemQuot :=
  Algebra.ofModule
    (fun _ _ _ ↦ ExprSemQuot.eval_injective <| funext fun _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ ExprSemQuot.eval_injective <| funext fun _ ↦ by simp [mul_left_comm])

/-- Pointwise partial order on `ExprSemQuot` induced by `Assn.ge`. -/
instance instPartialOrderExprSemQuot : PartialOrder ExprSemQuot where
  le x y := ∀ φ : LimitingGraph, ExprSemQuot.eval x φ ≤ ExprSemQuot.eval y φ
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ φ := (h₁ φ).trans (h₂ φ)
  le_antisymm _ _ h₁ h₂ := ExprSemQuot.eval_injective <| funext fun φ ↦ le_antisymm (h₁ φ) (h₂ φ)

/-- Ordered additive commutative monoid structure on `ExprSemQuot`. -/
instance instIsOrderedAddMonoidExprSemQuot : IsOrderedAddMonoid ExprSemQuot where
  add_le_add_left x y h z φ := by simp only [exprSemQuot_eval_add]; linarith [h φ]

/-- Ordered commutative ring structure on `ExprSemQuot`. -/
instance instIsOrderedRingExprSemQuot : IsOrderedRing ExprSemQuot :=
  have : ZeroLEOneClass ExprSemQuot :=
    ⟨fun φ ↦ by simp only [exprSemQuot_eval_zero, exprSemQuot_eval_one]; norm_num⟩
  IsOrderedRing.of_mul_nonneg fun x y hx hy φ ↦ by
    simp only [exprSemQuot_eval_zero, exprSemQuot_eval_mul]; exact mul_nonneg (hx φ) (hy φ)

/-- Ordered $\mathbb{R}$-module structure on `ExprSemQuot`. -/
instance instIsOrderedModuleRealExprSemQuot : IsOrderedModule ℝ ExprSemQuot where
  smul_le_smul_of_nonneg_left r hr x y h φ := by
    simp only [exprSemQuot_eval_smul]; exact mul_le_mul_of_nonneg_left (h φ) hr
  smul_le_smul_of_nonneg_right x hx r₁ r₂ hr φ := by
    simp only [exprSemQuot_eval_smul]; exact mul_le_mul_of_nonneg_right hr (hx φ)

/-- Semantic equivalence setoid on assertions modulo pointwise equality on $\Phi$. -/
@[expose] noncomputable def Assn.semSetoid : Setoid Assn where
  r A₁ A₂ := ∀ φ : LimitingGraph, A₁.eval φ = A₂.eval φ
  iseqv := ⟨fun _ _ ↦ rfl, fun h φ ↦ (h φ).symm, fun h₁ h₂ φ ↦ (h₁ φ).trans (h₂ φ)⟩

/-- Semantic Lindenbaum-Tarski quotient of assertions modulo pointwise equivalence on $\Phi$. -/
@[expose] def AssnSemQuot : Type := Quotient Assn.semSetoid

/-- Quotient projection from `Assn` to `AssnSemQuot`. -/
@[expose] noncomputable def AssnSemQuot.mk (A : Assn) : AssnSemQuot :=
  Quotient.mk Assn.semSetoid A

/-- Evaluation map embedding `AssnSemQuot` into $\Phi \to \mathbb{B}$. -/
@[expose] noncomputable def AssnSemQuot.eval (x : AssnSemQuot) : LimitingGraph → Bool :=
  Quotient.liftOn x Assn.eval fun _ _ h ↦ funext h

lemma AssnSemQuot.eval_injective : Function.Injective AssnSemQuot.eval := fun x y h ↦
  Quotient.inductionOn₂ x y (fun _ _ hEq ↦ Quotient.sound fun φ ↦ congrFun hEq φ) h

/-- Top element on `AssnSemQuot`. -/
noncomputable instance instTopAssnSemQuot : Top AssnSemQuot := ⟨AssnSemQuot.mk Assn.true⟩
/-- Bottom element on `AssnSemQuot`. -/
noncomputable instance instBotAssnSemQuot : Bot AssnSemQuot := ⟨AssnSemQuot.mk Assn.false⟩
/-- Supremum (disjunction) on `AssnSemQuot`. -/
noncomputable instance instSupAssnSemQuot : Max AssnSemQuot where
  max x y := Quotient.liftOn₂ x y (fun A₁ A₂ : Assn ↦ AssnSemQuot.mk (A₁.or A₂))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound fun φ ↦ by simp [h₁ φ, h₂ φ]
/-- Infimum (conjunction) on `AssnSemQuot`. -/
noncomputable instance instInfAssnSemQuot : Min AssnSemQuot where
  min x y := Quotient.liftOn₂ x y (fun A₁ A₂ : Assn ↦ AssnSemQuot.mk (A₁.and A₂))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound fun φ ↦ by simp [h₁ φ, h₂ φ]
/-- Complement (negation) on `AssnSemQuot`. -/
noncomputable instance instComplAssnSemQuot : Compl AssnSemQuot where
  compl x := Quotient.liftOn x (fun A : Assn ↦ AssnSemQuot.mk A.not)
    fun _ _ h ↦ Quotient.sound fun φ ↦ by simp [h φ]

@[simp] private lemma assnSemQuot_eval_top (φ : LimitingGraph) :
    AssnSemQuot.eval ⊤ φ = Bool.true := by rfl
@[simp] private lemma assnSemQuot_eval_bot (φ : LimitingGraph) :
    AssnSemQuot.eval ⊥ φ = Bool.false := by rfl
@[simp] private lemma assnSemQuot_eval_sup (x y : AssnSemQuot) (φ : LimitingGraph) :
    AssnSemQuot.eval (x ⊔ y) φ = (AssnSemQuot.eval x φ || AssnSemQuot.eval y φ) :=
  Quotient.inductionOn₂ x y fun _ _ ↦ by rfl
@[simp] private lemma assnSemQuot_eval_inf (x y : AssnSemQuot) (φ : LimitingGraph) :
    AssnSemQuot.eval (x ⊓ y) φ = (AssnSemQuot.eval x φ && AssnSemQuot.eval y φ) :=
  Quotient.inductionOn₂ x y fun A₁ A₂ ↦ Assn.eval_and A₁ A₂ φ
@[simp] private lemma assnSemQuot_eval_compl (x : AssnSemQuot) (φ : LimitingGraph) :
    AssnSemQuot.eval xᶜ φ = !AssnSemQuot.eval x φ :=
  Quotient.inductionOn x fun _ ↦ by rfl

/-- Boolean algebra structure on semantic equivalence classes of assertions. -/
noncomputable instance instBooleanAlgebraAssnSemQuot : BooleanAlgebra AssnSemQuot where
  sup := Max.max
  inf := Min.min
  le x y := ∀ φ : LimitingGraph, AssnSemQuot.eval x φ ≤ AssnSemQuot.eval y φ
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ φ := (h₁ φ).trans (h₂ φ)
  le_antisymm _ _ h₁ h₂ := AssnSemQuot.eval_injective <| funext fun φ ↦ le_antisymm (h₁ φ) (h₂ φ)
  le_sup_left x y φ := by
    simp only [assnSemQuot_eval_sup]; cases x.eval φ <;> cases y.eval φ <;> decide
  le_sup_right x y φ := by
    simp only [assnSemQuot_eval_sup]; cases x.eval φ <;> cases y.eval φ <;> decide
  sup_le x y z h₁ h₂ φ := by
    have h₁' := h₁ φ; have h₂' := h₂ φ; simp only [assnSemQuot_eval_sup]
    revert h₁' h₂'; cases x.eval φ <;> cases y.eval φ <;> cases z.eval φ <;> decide
  inf_le_left x y φ := by
    simp only [assnSemQuot_eval_inf]; cases x.eval φ <;> cases y.eval φ <;> decide
  inf_le_right x y φ := by
    simp only [assnSemQuot_eval_inf]; cases x.eval φ <;> cases y.eval φ <;> decide
  le_inf x y z h₁ h₂ φ := by
    have h₁' := h₁ φ; have h₂' := h₂ φ; simp only [assnSemQuot_eval_inf]
    revert h₁' h₂'; cases x.eval φ <;> cases y.eval φ <;> cases z.eval φ <;> decide
  le_sup_inf x y z φ := by
    simp only [assnSemQuot_eval_inf, assnSemQuot_eval_sup]
    cases x.eval φ <;> cases y.eval φ <;> cases z.eval φ <;> decide
  le_top x φ := by simp only [assnSemQuot_eval_top]; cases x.eval φ <;> decide
  bot_le x φ := by simp only [assnSemQuot_eval_bot]; cases x.eval φ <;> decide
  inf_compl_le_bot x φ := by
    simp only [assnSemQuot_eval_inf, assnSemQuot_eval_compl, assnSemQuot_eval_bot]
    cases x.eval φ <;> decide
  top_le_sup_compl x φ := by
    simp only [assnSemQuot_eval_top, assnSemQuot_eval_sup, assnSemQuot_eval_compl]
    cases x.eval φ <;> decide
  sdiff x y := x ⊓ yᶜ
  himp x y := y ⊔ xᶜ
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-! ### 4. Isomorphism, $[0, 1]$ bounds, complete graph sets, and density identities -/

/-- Isomorphic pattern graphs define equal density expressions on every limiting graph. -/
theorem valid_eq_of_isIso {H H' : NatGraph} (h : H.IsIso H') :
    (Assn.eq (Expr.graph H) (Expr.graph H')).Valid := by
  rw [valid_eq_iff]; intro φ; obtain ⟨G, -, hlim⟩ := φ.exists_convergent_seq
  have hcongr : (fun n ↦ inducedDensity H (G n)) = fun n ↦ inducedDensity H' (G n) :=
    funext fun n ↦ inducedDensity_congr h (NatGraph.IsIso.refl (G n))
  exact tendsto_nhds_unique (hcongr ▸ hlim H) (hlim H')

/-- Every pattern graph $H \in \mathcal{G}$ satisfies $1 \geq H \land H \geq 0$ on all limiting
graphs. -/
theorem valid_one_ge_and_ge_zero (H : NatGraph) :
    (Assn.and (Assn.ge Expr.one (Expr.graph H)) (Assn.ge (Expr.graph H) Expr.zero)).Valid := by
  rw [valid_and_iff]
  exact ⟨(valid_ge_iff _ _).mpr fun φ ↦ by simpa using φ.le_one H,
    (valid_ge_iff _ _).mpr fun φ ↦ by simpa using φ.nonneg H⟩

/-- A finite set of graphs $\mathcal{H}$ is a complete set of graphs on a finite vertex set
$V \subseteq \mathbb{N}$ if every member of $\mathcal{H}$ has vertex set $V$ and every graph on $V$
is isomorphic to a unique member of $\mathcal{H}$. -/
def IsCompleteGraphSet (V : Finset ℕ) (𝓗 : Finset NatGraph) : Prop :=
  (∀ H ∈ 𝓗, H.verts = V) ∧ ∀ G : NatGraph, G.verts = V → ∃! H, H ∈ 𝓗 ∧ G.IsIso H
lemma isCompleteGraphSet_def (V : Finset ℕ) (𝓗 : Finset NatGraph) :
    IsCompleteGraphSet V 𝓗 ↔
      (∀ H ∈ 𝓗, H.verts = V) ∧ ∀ G : NatGraph, G.verts = V → ∃! H, H ∈ 𝓗 ∧ G.IsIso H := by rfl

private lemma ofGraph_isIso_iff (H G : NatGraph) :
    (FlagAlgebra.Flag.ofGraph H.graph).IsIso (FlagAlgebra.Flag.ofGraph G.graph) ↔ H.IsIso G := by
  rw [NatGraph.isIso_def]; exact ⟨fun ⟨φ⟩ ↦ ⟨φ.toIso⟩, fun ⟨e⟩ ↦ ⟨⟨e, fun i ↦ Fin.elim0 i⟩⟩⟩

private lemma ofGraph_unlabeled (G : NatGraph) :
    (FlagAlgebra.Flag.ofGraph G.graph).unlabeled = Finset.univ := by ext v; simp

private lemma ofGraph_matches_iff (H G : NatGraph) (S : Finset ↥G.verts) :
    (FlagAlgebra.Flag.ofGraph H.graph).Matches (FlagAlgebra.Flag.ofGraph G.graph) S ↔
      Nonempty (H.graph ≃g G.graph.induce (S : Set ↥G.verts)) := by
  rw [FlagAlgebra.Flag.matches_def]
  have hdisj : Disjoint (Set.range (FlagAlgebra.Flag.ofGraph G.graph).embed) (S : Set ↥G.verts) :=
    by simp
  let eqv : Fin 0 ⊕ ↥S ≃ ↥(S : Set ↥G.verts) :=
    { toFun := fun | Sum.inl i => Fin.elim0 i | Sum.inr x => x
      invFun := Sum.inr
      left_inv := fun | Sum.inl i => Fin.elim0 i | Sum.inr _ => rfl
      right_inv := fun _ ↦ rfl }
  have isoInd : ((FlagAlgebra.Flag.ofGraph G.graph).induce S hdisj).graph ≃g
      G.graph.induce (S : Set ↥G.verts) :=
    ⟨eqv, fun {a b} ↦ by
      cases a with
      | inl i => exact Fin.elim0 i
      | inr _ => cases b with
        | inl j => exact Fin.elim0 j
        | inr _ => simp [eqv, FlagAlgebra.Flag.induce_adj_iff]⟩
  exact ⟨fun ⟨_, ⟨φ⟩⟩ ↦ ⟨φ.toIso.trans isoInd⟩,
    fun ⟨e⟩ ↦ ⟨hdisj, ⟨⟨e.trans isoInd.symm, fun i ↦ Fin.elim0 i⟩⟩⟩⟩

/-- Unlabelled `FlagAlgebra.subflagDensity` on `Flag.ofGraph` coincides with `inducedDensity`. -/
theorem subflagDensity_ofGraph (H G : NatGraph) :
    FlagAlgebra.subflagDensity
      (FlagAlgebra.Flag.ofGraph H.graph) (FlagAlgebra.Flag.ofGraph G.graph) =
      inducedDensity H G := by
  classical
  rw [FlagAlgebra.subflagDensity_def, inducedDensity_def, SimpleGraph.inducedSubgraphDensity_def,
    SimpleGraph.inducedSubgraphCount_def, ofGraph_unlabeled]
  simp only [Nat.sub_zero]; congr 2; norm_cast; congr 1
  refine Finset.filter_congr fun S _ ↦ ?_
  rw [← FlagAlgebra.Flag.matches_def, ofGraph_matches_iff]

private lemma card_verts_eq_of_order {n : ℕ} {G : NatGraph} (hG : G.order = n) :
    Fintype.card ↥G.verts = 0 + n := by
  rw [Fintype.card_coe, zero_add, ← NatGraph.order_def, hG]

private noncomputable def toFlagClassOfOrder {n : ℕ} (G : NatGraph) (hG : G.order = n) :
    FlagAlgebra.FlagClass FlagAlgebra.emptyType n :=
  (FlagAlgebra.Flag.ofGraph G.graph).toFlagClass (card_verts_eq_of_order hG)

private lemma toFlagClassOfOrder_eq_iff {n : ℕ} {G₁ G₂ : NatGraph}
    (h₁ : G₁.order = n) (h₂ : G₂.order = n) :
    toFlagClassOfOrder G₁ h₁ = toFlagClassOfOrder G₂ h₂ ↔ G₁.IsIso G₂ := by
  have hrhs := FlagAlgebra.Flag.toFlagClass_def (FlagAlgebra.Flag.ofGraph G₂.graph)
    (card_verts_eq_of_order h₂)
  rw [toFlagClassOfOrder, toFlagClassOfOrder, hrhs, FlagAlgebra.Flag.toFlagClass_eq_mk_iff]
  have hiso := (FlagAlgebra.Flag.ofGraph G₂.graph).isIso_mapEquiv
    (Fintype.equivFinOfCardEq (card_verts_eq_of_order h₂))
  exact ⟨fun h ↦ (ofGraph_isIso_iff G₁ G₂).mp (h.trans hiso.symm),
    fun h ↦ ((ofGraph_isIso_iff G₁ G₂).mpr h).trans hiso⟩

private lemma density_toFlagClassOfOrder {n₁ n₂ : ℕ} (H G : NatGraph)
    (hH : H.order = n₁) (hG : G.order = n₂) :
    (toFlagClassOfOrder H hH).density (toFlagClassOfOrder G hG) = inducedDensity H G := by
  rw [toFlagClassOfOrder, toFlagClassOfOrder, FlagAlgebra.Flag.toFlagClass_def,
    FlagAlgebra.Flag.toFlagClass_def, FlagAlgebra.FlagClass.density_mk,
    FlagAlgebra.subflagDensity_congr ((FlagAlgebra.Flag.ofGraph H.graph).isIso_mapEquiv _).symm
      ((FlagAlgebra.Flag.ofGraph G.graph).isIso_mapEquiv _).symm, subflagDensity_ofGraph]

private noncomputable def natGraphOfFlagClass (V : Finset ℕ)
    (c : FlagAlgebra.FlagClass FlagAlgebra.emptyType V.card) : NatGraph :=
  ⟨V, c.out.graph.comap (Fintype.equivFinOfCardEq (n := 0 + V.card) (by simp))⟩

private lemma order_natGraphOfFlagClass (V : Finset ℕ)
    (c : FlagAlgebra.FlagClass FlagAlgebra.emptyType V.card) :
    (natGraphOfFlagClass V c).order = V.card := by rw [natGraphOfFlagClass, NatGraph.order_mk]

private lemma toFlagClassOfOrder_natGraphOfFlagClass (V : Finset ℕ)
    (c : FlagAlgebra.FlagClass FlagAlgebra.emptyType V.card) :
    toFlagClassOfOrder (natGraphOfFlagClass V c) (order_natGraphOfFlagClass V c) = c := by
  conv_rhs => rw [← FlagAlgebra.FlagClass.mk_out c]
  rw [toFlagClassOfOrder, FlagAlgebra.Flag.toFlagClass_eq_mk_iff, natGraphOfFlagClass]
  exact ⟨⟨⟨Fintype.equivFinOfCardEq (n := 0 + V.card) (by simp), Iff.rfl⟩, fun i ↦ Fin.elim0 i⟩⟩

private lemma order_eq_of_verts_eq {G : NatGraph} {V : Finset ℕ} (h : G.verts = V) :
    G.order = V.card := by rw [NatGraph.order_def, h]

/-- Canonical bijection between a complete set of graphs $\mathcal{H}$ on $V$ and
`FlagAlgebra.FlagClass FlagAlgebra.emptyType V.card`. -/
noncomputable def completeGraphSetEquivFlagClass {V : Finset ℕ} {𝓗 : Finset NatGraph}
    (h𝓗 : IsCompleteGraphSet V 𝓗) :
    ↥𝓗 ≃ FlagAlgebra.FlagClass FlagAlgebra.emptyType V.card := by
  classical
  refine Equiv.ofBijective
    (fun H : ↥𝓗 ↦ toFlagClassOfOrder H.1 (order_eq_of_verts_eq (h𝓗.1 H.1 H.2))) ⟨?_, ?_⟩
  · intro ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ hEq
    exact Subtype.ext ((h𝓗.2 H₁ (h𝓗.1 H₁ h₁)).unique ⟨h₁, NatGraph.IsIso.refl H₁⟩
      ⟨h₂, (toFlagClassOfOrder_eq_iff _ _).mp hEq⟩)
  · intro c
    obtain ⟨H, ⟨hH, hiso⟩, -⟩ := h𝓗.2 (natGraphOfFlagClass V c) rfl
    exact ⟨⟨H, hH⟩, ((toFlagClassOfOrder_eq_iff (order_eq_of_verts_eq (h𝓗.1 H hH))
      (order_natGraphOfFlagClass V c)).mpr hiso.symm).trans
      (toFlagClassOfOrder_natGraphOfFlagClass V c)⟩

/-- Every finite subset $V \subseteq \mathbb{N}$ admits a finite complete set of graphs on $V$. -/
theorem exists_completeGraphSet (V : Finset ℕ) : ∃ 𝓗 : Finset NatGraph, IsCompleteGraphSet V 𝓗 := by
  classical
  let 𝓗 := (Finset.univ : Finset (FlagAlgebra.FlagClass FlagAlgebra.emptyType V.card)).image
    (natGraphOfFlagClass V)
  refine ⟨𝓗, fun H hH ↦ ?_, fun G hGV ↦ ?_⟩
  · rcases Finset.mem_image.mp hH with ⟨c, _, rfl⟩; rfl
  · let cG := toFlagClassOfOrder G (order_eq_of_verts_eq hGV)
    refine ⟨natGraphOfFlagClass V cG, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ cG), ?_⟩, ?_⟩
    · exact (toFlagClassOfOrder_eq_iff (order_eq_of_verts_eq hGV)
        (order_natGraphOfFlagClass V cG)).mp (toFlagClassOfOrder_natGraphOfFlagClass V cG).symm
    · rintro H ⟨hH, hiso⟩; rcases Finset.mem_image.mp hH with ⟨c, _, rfl⟩
      have hc : c = cG := by
        rw [← toFlagClassOfOrder_natGraphOfFlagClass V c]
        exact (toFlagClassOfOrder_eq_iff (order_natGraphOfFlagClass V c)
          (order_eq_of_verts_eq hGV)).mpr hiso.symm
      rw [hc]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Partition of unity: for any complete set of graphs $\mathcal{H}$ on $V$, the sum
$\sum_{H \in \mathcal{H}} H = 1$ is valid. -/
theorem valid_sum_eq_one {V : Finset ℕ} {𝓗 : Finset NatGraph} (h𝓗 : IsCompleteGraphSet V 𝓗) :
    (Assn.eq (Expr.finsetSum 𝓗 Expr.graph) Expr.one).Valid := by
  rw [valid_eq_iff]; intro φ; simp only [Expr.eval_finsetSum, Expr.eval_graph, Expr.eval_one]
  obtain ⟨G, hG, hlim⟩ := φ.exists_convergent_seq
  have hinc : IsIncreasingGraphSeq G := ((isConvergentGraphSeq_def G).mp hG).1
  have hsum_lim := tendsto_finset_sum_real 𝓗 fun H _ ↦ hlim H
  have hev : (fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[atTop] fun n ↦ ∑ H ∈ 𝓗, inducedDensity H (G n) := by
    filter_upwards [Filter.eventually_ge_atTop V.card] with n hn
    rw [← Finset.sum_coe_sort 𝓗,
      ← FlagAlgebra.FlagClass.sum_density_eq_one (toFlagClassOfOrder (G n) rfl)
        (hn.trans (hinc.id_le_order n)), ← (completeGraphSetEquivFlagClass h𝓗).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (toFlagClassOfOrder x.1 (order_eq_of_verts_eq (h𝓗.1 x.1 x.2))).density
      (toFlagClassOfOrder (G n) rfl) = inducedDensity x.1 (G n)
    exact density_toFlagClassOfOrder x.1 (G n) _ rfl
  exact tendsto_nhds_unique hsum_lim (tendsto_const_nhds.congr' hev)

/-- Upward graph decomposition: for any complete set of graphs $\mathcal{H}$ on $V$ and any graph
$H$ with $v(H) \leq |V|$, the equation $H = \sum_{H' \in \mathcal{H}} p(H, H') \cdot H'$ is
valid. -/
theorem valid_graph_decomposition {V : Finset ℕ} {𝓗 : Finset NatGraph}
    (h𝓗 : IsCompleteGraphSet V 𝓗) {H : NatGraph} (hH : H.order ≤ V.card) :
    (Assn.eq (Expr.graph H)
      (Expr.finsetSum 𝓗 fun H' ↦ Expr.smul (inducedDensity H H') (Expr.graph H'))).Valid := by
  rw [valid_eq_iff]; intro φ; simp only [Expr.eval_graph, Expr.eval_finsetSum, Expr.eval_smul]
  obtain ⟨G, hG, hlim⟩ := φ.exists_convergent_seq
  have hinc : IsIncreasingGraphSeq G := ((isConvergentGraphSeq_def G).mp hG).1
  have hsum_lim := tendsto_finset_sum_real 𝓗 fun H' _ ↦ (hlim H').const_mul (inducedDensity H H')
  have hev : (fun n ↦ ∑ H' ∈ 𝓗, inducedDensity H H' * inducedDensity H' (G n)) =ᶠ[atTop]
      fun n ↦ inducedDensity H (G n) := by
    filter_upwards [Filter.eventually_ge_atTop V.card] with n hn
    rw [← density_toFlagClassOfOrder H (G n) rfl rfl,
      FlagAlgebra.FlagClass.density_eq_sum_mul _ _ hH (hn.trans (hinc.id_le_order n)),
      ← (completeGraphSetEquivFlagClass h𝓗).sum_comp, ← Finset.sum_coe_sort 𝓗]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hH'ord := order_eq_of_verts_eq (h𝓗.1 x.1 x.2)
    change _ = (toFlagClassOfOrder H rfl).density (toFlagClassOfOrder x.1 hH'ord) *
        (toFlagClassOfOrder x.1 hH'ord).density (toFlagClassOfOrder (G n) rfl)
    rw [density_toFlagClassOfOrder, density_toFlagClassOfOrder]
  exact tendsto_nhds_unique (hlim H) (hsum_lim.congr' hev)

/-- Probability $r_H$ that uniformly random disjoint vertex subsets $\mathbf{U}_1, \mathbf{U}_2
\subseteq V(H)$ of sizes $v(H_1)$ and $v(H_2)$ satisfy $H[\mathbf{U}_1] \simeq H_1$ and
$H[\mathbf{U}_2] \simeq H_2$, defined via canonical `FlagAlgebra.pairDensity`. -/
noncomputable def disjointPairDensity (H₁ H₂ H : NatGraph) : ℝ :=
  FlagAlgebra.pairDensity (FlagAlgebra.Flag.ofGraph H₁.graph)
    (FlagAlgebra.Flag.ofGraph H₂.graph) (FlagAlgebra.Flag.ofGraph H.graph)
lemma disjointPairDensity_def (H₁ H₂ H : NatGraph) :
    disjointPairDensity H₁ H₂ H =
      FlagAlgebra.pairDensity (FlagAlgebra.Flag.ofGraph H₁.graph)
        (FlagAlgebra.Flag.ofGraph H₂.graph) (FlagAlgebra.Flag.ofGraph H.graph) := by rfl

private lemma induce_map_isIso_iff (K H : NatGraph) (S : Finset ↥H.verts) :
    (FlagAlgebra.Flag.ofGraph K.graph).Matches (FlagAlgebra.Flag.ofGraph H.graph) S ↔
      (H.induce (S.map (Function.Embedding.subtype _))
        (fun _ hx ↦ by rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2)).IsIso K := by
  rw [ofGraph_matches_iff, NatGraph.isIso_def]
  let U := S.map (Function.Embedding.subtype fun x ↦ x ∈ H.verts)
  have hUsub : U ⊆ H.verts := fun _ hx ↦ by rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  let eqv : ↥U ≃ ↥(S : Set ↥H.verts) :=
    { toFun := fun x ↦ ⟨⟨x.1, hUsub x.2⟩, by
        rcases Finset.mem_map.mp x.2 with ⟨y, hy, hyx⟩
        have : (⟨x.1, hUsub x.2⟩ : ↥H.verts) = y := Subtype.ext hyx.symm
        rwa [this]⟩
      invFun := fun y ↦ ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have isoUS : (H.induce U hUsub).graph ≃g H.graph.induce (S : Set ↥H.verts) := ⟨eqv, Iff.rfl⟩
  exact ⟨fun ⟨e⟩ ↦ ⟨isoUS.trans e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm.trans isoUS⟩⟩

private lemma attach_filter_map_eq {V U : Finset ℕ} (hU : U ⊆ V) :
    (V.attach.filter fun y ↦ y.1 ∈ U).map (Function.Embedding.subtype _) = U := by
  ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨a, _, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hU hx, hx, rfl⟩⟩

/-- Explicit subset-pair probability formula for `disjointPairDensity` over ordered disjoint subset
pairs `(U₁, U₂) ∈ FlagAlgebra.disjointPairs H.verts H₁.order H₂.order`. -/
theorem disjointPairDensity_eq_subset_prob (H₁ H₂ H : NatGraph)
    [DecidablePred fun p : { p // p ∈ FlagAlgebra.disjointPairs H.verts H₁.order H₂.order } ↦
      (H.induce p.1.1 (FlagAlgebra.mem_disjointPairs.mp p.2).1).IsIso H₁ ∧
        (H.induce p.1.2 (FlagAlgebra.mem_disjointPairs.mp p.2).2.2.1).IsIso H₂] :
    disjointPairDensity H₁ H₂ H =
      ((((FlagAlgebra.disjointPairs H.verts H₁.order H₂.order).attach.filter fun p ↦
          (H.induce p.1.1 (FlagAlgebra.mem_disjointPairs.mp p.2).1).IsIso H₁ ∧
            (H.induce p.1.2 (FlagAlgebra.mem_disjointPairs.mp p.2).2.2.1).IsIso H₂).card : ℝ) /
        ((FlagAlgebra.disjointPairs H.verts H₁.order H₂.order).card : ℝ)) := by
  classical
  rw [disjointPairDensity_def, FlagAlgebra.pairDensity_def, FlagAlgebra.pairCount_def,
    ofGraph_unlabeled, FlagAlgebra.card_disjointPairs]
  simp only [Nat.sub_zero, Fintype.card_coe, ← NatGraph.order_def]; congr 2
  let emb : ↥H.verts ↪ ℕ := Function.Embedding.subtype _
  refine Finset.card_bij
    (fun p hp ↦ ⟨(p.1.map emb, p.2.map emb), by
      have hp' := FlagAlgebra.mem_disjointPairs.mp (Finset.mem_filter.mp hp).1
      refine FlagAlgebra.mem_disjointPairs.mpr ⟨?_, by simp [hp'.2.1], ?_, by simp [hp'.2.2.2.1],
        FlagAlgebra.disjoint_map_embedding emb hp'.2.2.2.2⟩
      · intro x hx; rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
      · intro x hx; rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩) ?_ ?_ ?_
  · intro ⟨S₁, S₂⟩ hp; rcases Finset.mem_filter.mp hp with ⟨_, hm₁, hm₂⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
      (induce_map_isIso_iff H₁ H S₁).mp hm₁, (induce_map_isIso_iff H₂ H S₂).mp hm₂⟩
  · intro ⟨S₁, S₂⟩ _ ⟨T₁, T₂⟩ _ hEq
    exact Prod.ext (Finset.map_injective emb (congrArg (Prod.fst ∘ Subtype.val) hEq))
      (Finset.map_injective emb (congrArg (Prod.snd ∘ Subtype.val) hEq))
  · rintro ⟨⟨U₁, U₂⟩, hU⟩ hUfilt
    have hUp := FlagAlgebra.mem_disjointPairs.mp hU
    let S₁ : Finset ↥H.verts := H.verts.attach.filter fun y ↦ y.1 ∈ U₁
    let S₂ : Finset ↥H.verts := H.verts.attach.filter fun y ↦ y.1 ∈ U₂
    have hmap₁ : S₁.map emb = U₁ := attach_filter_map_eq hUp.1
    have hmap₂ : S₂.map emb = U₂ := attach_filter_map_eq hUp.2.2.1
    have hdisjS : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦
      Finset.disjoint_left.mp hUp.2.2.2.2 (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
    have hSmem : (S₁, S₂) ∈ FlagAlgebra.disjointPairs Finset.univ H₁.order H₂.order :=
      FlagAlgebra.mem_disjointPairs.mpr ⟨Finset.subset_univ _,
        by simpa using (congrArg Finset.card hmap₁).trans hUp.2.1, Finset.subset_univ _,
        by simpa using (congrArg Finset.card hmap₂).trans hUp.2.2.2.1, hdisjS⟩
    rcases (Finset.mem_filter.mp hUfilt).2 with ⟨hiso₁, hiso₂⟩
    refine ⟨(S₁, S₂), Finset.mem_filter.mpr ⟨hSmem, ?_, ?_⟩, Subtype.ext (Prod.ext hmap₁ hmap₂)⟩
    · rw [induce_map_isIso_iff]; convert hiso₁
    · rw [induce_map_isIso_iff]; convert hiso₂

private lemma pairDensity_toFlagClassOfOrder {n₁ n₂ m : ℕ} (H₁ H₂ G : NatGraph)
    (h₁ : H₁.order = n₁) (h₂ : H₂.order = n₂) (hG : G.order = m) :
    (toFlagClassOfOrder H₁ h₁).pairDensity (toFlagClassOfOrder H₂ h₂) (toFlagClassOfOrder G hG) =
      disjointPairDensity H₁ H₂ G := by
  rw [toFlagClassOfOrder, toFlagClassOfOrder, toFlagClassOfOrder,
    FlagAlgebra.Flag.toFlagClass_def, FlagAlgebra.Flag.toFlagClass_def,
    FlagAlgebra.Flag.toFlagClass_def, FlagAlgebra.FlagClass.pairDensity_mk,
    FlagAlgebra.pairDensity_congr ((FlagAlgebra.Flag.ofGraph H₁.graph).isIso_mapEquiv _).symm
      ((FlagAlgebra.Flag.ofGraph H₂.graph).isIso_mapEquiv _).symm
      ((FlagAlgebra.Flag.ofGraph G.graph).isIso_mapEquiv _).symm, disjointPairDensity_def]

private lemma tendsto_choose_sub_div_choose (n₁ n₂ : ℕ) :
    Tendsto (fun m : ℕ ↦ ((m - n₁).choose n₂ : ℝ) / (m.choose n₂ : ℝ)) atTop (𝓝 1) := by
  induction n₂ with
  | zero => simp
  | succ k ih =>
    have hdiv : Tendsto (fun m : ℕ ↦ (n₁ : ℝ) / ((m - k : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_sub_atTop_nat k))
    have hfac := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv; rw [sub_zero] at hfac
    have hprod := ih.mul hfac; rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (n₁ + k + 1)] with m hm
    have hc₁ : (((m - n₁).choose (k + 1) : ℕ) : ℝ) * (k + 1 : ℝ) =
        ((m - n₁).choose k : ℝ) * ((m - n₁ - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (m - n₁) k
    have hc₂ : ((m.choose (k + 1) : ℕ) : ℝ) * (k + 1 : ℝ) =
        (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq m k
    have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    have hmk_ne : ((m - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch_ne : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hch_succ_ne : (m.choose (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hsub : ((m - n₁ - k : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) - (n₁ : ℝ) := by
      have hcast : ((m - n₁ - k : ℕ) : ℝ) + (n₁ : ℝ) = ((m - k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m - n₁ - k + n₁ = m - k)
      linarith
    rw [eq_div_iff hch_succ_ne]; apply mul_right_cancel₀ hk_ne
    calc
      (((m - n₁).choose k : ℝ) / (m.choose k : ℝ) * (1 - (n₁ : ℝ) / ((m - k : ℕ) : ℝ)) *
          (m.choose (k + 1) : ℝ)) * (k + 1 : ℝ)
        = (((m - n₁).choose k : ℝ) / (m.choose k : ℝ) * (m.choose k : ℝ)) *
            ((1 - (n₁ : ℝ) / ((m - k : ℕ) : ℝ)) * ((m - k : ℕ) : ℝ)) := by
          rw [mul_assoc _ (m.choose (k + 1) : ℝ), hc₂]; ring
      _ = ((m - n₁).choose k : ℝ) * (((m - k : ℕ) : ℝ) - (n₁ : ℝ)) := by
          rw [div_mul_cancel₀ _ hch_ne, sub_mul, one_mul, div_mul_cancel₀ _ hmk_ne]
      _ = ((m - n₁).choose (k + 1) : ℝ) * (k + 1 : ℝ) := by rw [← hsub, ← hc₁]

/-- Eliminating the constant $1$: the equation $1 = \emptyset$ is valid in flag algebra. -/
theorem valid_one_eq_emptyNatGraph : (Assn.eq Expr.one (Expr.graph emptyNatGraph)).Valid := by
  rw [valid_eq_iff]; intro φ; simp only [Expr.eval_one, Expr.eval_graph]
  obtain ⟨G, -, hlim⟩ := φ.exists_convergent_seq
  have h1 : (fun n ↦ inducedDensity emptyNatGraph (G n)) = fun _ ↦ (1 : ℝ) :=
    funext fun n ↦ inducedDensity_emptyNatGraph (G n)
  exact tendsto_nhds_unique tendsto_const_nhds (h1 ▸ hlim emptyNatGraph)

/-- Eliminating multiplication: for any complete set of graphs $\mathcal{H}$ on $V$ and any pair
of graphs $H_1, H_2$ with $v(H_1) + v(H_2) \leq |V|$, the equation
$H_1 \cdot H_2 = \sum_{H \in \mathcal{H}} r_H \cdot H$ is valid. -/
theorem valid_mul_elimination {V : Finset ℕ} {𝓗 : Finset NatGraph}
    (h𝓗 : IsCompleteGraphSet V 𝓗) {H₁ H₂ : NatGraph} (hord : H₁.order + H₂.order ≤ V.card) :
    (Assn.eq (Expr.mul (Expr.graph H₁) (Expr.graph H₂))
      (Expr.finsetSum 𝓗 fun H ↦ Expr.smul (disjointPairDensity H₁ H₂ H) (Expr.graph H))).Valid := by
  rw [valid_eq_iff]; intro φ
  simp only [Expr.eval_mul, Expr.eval_graph, Expr.eval_finsetSum, Expr.eval_smul]
  obtain ⟨G, hG, hlim⟩ := φ.exists_convergent_seq
  have hinc : IsIncreasingGraphSeq G := ((isConvergentGraphSeq_def G).mp hG).1
  have hmul_lim := (hlim H₁).mul (hlim H₂)
  have hsum_lim :=
    tendsto_finset_sum_real 𝓗 fun H _ ↦ (hlim H).const_mul (disjointPairDensity H₁ H₂ H)
  have hbase := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_choose_sub_div_choose H₁.order H₂.order); rw [sub_self] at hbase
  have herr_zero := hbase.comp hinc.tendsto_order_atTop
  have herr_neg_zero := herr_zero.neg; rw [neg_zero] at herr_neg_zero
  have hdiff_bounds : ∀ᶠ n in atTop,
      -(1 - (((G n).order - H₁.order).choose H₂.order : ℝ) / (((G n).order).choose H₂.order : ℝ)) ≤
        inducedDensity H₁ (G n) * inducedDensity H₂ (G n) -
          ∑ H ∈ 𝓗, disjointPairDensity H₁ H₂ H * inducedDensity H (G n) ∧
        inducedDensity H₁ (G n) * inducedDensity H₂ (G n) -
          ∑ H ∈ 𝓗, disjointPairDensity H₁ H₂ H * inducedDensity H (G n) ≤
          1 - (((G n).order - H₁.order).choose H₂.order : ℝ) /
            (((G n).order).choose H₂.order : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop V.card] with n hn
    apply abs_le.mp
    have hVord : V.card ≤ (G n).order := hn.trans (hinc.id_le_order n)
    have hpair_sum : ∑ H ∈ 𝓗, disjointPairDensity H₁ H₂ H * inducedDensity H (G n) =
        (toFlagClassOfOrder H₁ rfl).pairDensity (toFlagClassOfOrder H₂ rfl)
          (toFlagClassOfOrder (G n) rfl) := by
      rw [FlagAlgebra.FlagClass.pairDensity_eq_sum_mul _ _ _ hord hVord,
        ← (completeGraphSetEquivFlagClass h𝓗).sum_comp, ← Finset.sum_coe_sort 𝓗]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hHord := order_eq_of_verts_eq (h𝓗.1 x.1 x.2)
      change _ = (toFlagClassOfOrder H₁ rfl).pairDensity (toFlagClassOfOrder H₂ rfl)
          (toFlagClassOfOrder x.1 hHord) *
        (toFlagClassOfOrder x.1 hHord).density (toFlagClassOfOrder (G n) rfl)
      rw [pairDensity_toFlagClassOfOrder, density_toFlagClassOfOrder]
    rw [hpair_sum, ← density_toFlagClassOfOrder H₁ (G n) rfl rfl,
      ← density_toFlagClassOfOrder H₂ (G n) rfl rfl]
    exact FlagAlgebra.FlagClass.abs_density_mul_sub_pairDensity_le _ _ _ (hord.trans hVord)
  have hdiff_zero := tendsto_of_tendsto_of_tendsto_of_le_of_le' herr_neg_zero herr_zero
    (hdiff_bounds.mono fun _ h ↦ h.1) (hdiff_bounds.mono fun _ h ↦ h.2)
  have hsub_eq := tendsto_nhds_unique (hmul_lim.sub hsum_lim) hdiff_zero
  linarith

/-! ### 5. Symbolic assertions for extremal graph problems -/

/-- Symbolic flag-algebra assertion $(\bigwedge_{F \in \mathcal{F}} F = 0) \implies H \leq c$ for
the asymptotic Turán-type problem. -/
noncomputable def turanAssertion (H : NatGraph) (ℱ : Finset NatGraph) (c : ℝ) : Assn :=
  Assn.imp (Assn.finsetAnd ℱ fun F ↦ Assn.eq (Expr.graph F) Expr.zero)
    (Assn.le (Expr.graph H) (Expr.const c))
lemma turanAssertion_def (H : NatGraph) (ℱ : Finset NatGraph) (c : ℝ) :
    turanAssertion H ℱ c =
      Assn.imp (Assn.finsetAnd ℱ fun F ↦ Assn.eq (Expr.graph F) Expr.zero)
        (Assn.le (Expr.graph H) (Expr.const c)) := by rfl

@[simp] theorem valid_turanAssertion_iff (H : NatGraph) (ℱ : Finset NatGraph) (c : ℝ) :
    (turanAssertion H ℱ c).Valid ↔
      ∀ φ : LimitingGraph, (∀ F ∈ ℱ, φ F = 0) → φ H ≤ c := by
  rw [turanAssertion_def, valid_imp_iff]; refine forall_congr' fun φ ↦ ?_; simp

/-- Symbolic flag-algebra assertion $K_s + I_t \geq c'$ for the asymptotic Ramsey multiplicity
problem. -/
def ramseyAssertion (s t : ℕ) (c' : ℝ) : Assn :=
  Assn.ge (Expr.add (Expr.graph (completeNatGraph s)) (Expr.graph (edgelessNatGraph t)))
    (Expr.const c')
lemma ramseyAssertion_def (s t : ℕ) (c' : ℝ) :
    ramseyAssertion s t c' =
      Assn.ge (Expr.add (Expr.graph (completeNatGraph s)) (Expr.graph (edgelessNatGraph t)))
        (Expr.const c') := by rfl

@[simp] theorem valid_ramseyAssertion_iff (s t : ℕ) (c' : ℝ) :
    (ramseyAssertion s t c').Valid ↔
      ∀ φ : LimitingGraph, c' ≤ φ (completeNatGraph s) + φ (edgelessNatGraph t) := by
  rw [ramseyAssertion_def, valid_ge_iff]; refine forall_congr' fun φ ↦ ?_; simp

end Papers.arxiv_2601_12741
