module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aifa Wang and Lili Wang, "Finite identity bases
   for flat semirings of linear words", arXiv:2609.14349, https://arxiv.org/abs/2609.14349.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.AddIdempotent
public import PaperLib.Algebra.Semiring.AddIdempotentWord
public import PaperLib.Algebra.Semiring.AdditivelyIdempotent
public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
import TauCeti.ModelTheory.Syntax
import TauCeti.ModelTheory.Term.Substitution

/-!
# Expanded Semiring Signature `(+, *, 0)` and Polynomial Monomial-Set Normal Forms

This module formalizes the expanded first-order algebraic signature `(+, *, 0)` (`aiZeroLang`),
its syntactic and model-theoretic relationship with the constant-free signature
`FirstOrder.Language.addIdempSemiring` (`(+, *)`), and the canonical nonempty finite monomial-set
(polynomial) normal forms of zero-free terms modulo the additively idempotent semiring axioms.
All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.«arxiv-2609.14349».AiZeroFunc`, `Papers.«arxiv-2609.14349».aiZeroLang`,
  `Papers.«arxiv-2609.14349».CompatibleAiZero`, `Papers.«arxiv-2609.14349».toAiZeroStructure`:
  the expanded algebraic language `(+, *, 0)` and its canonical structure on any
  `AddIdempSemiring` equipped with `Zero`.
- `Papers.«arxiv-2609.14349».zeroTerm`, `Papers.«arxiv-2609.14349».addTerm₀`,
  `Papers.«arxiv-2609.14349».mulTerm₀`, `Papers.«arxiv-2609.14349».powSuccTerm₀`,
  `Papers.«arxiv-2609.14349».term_ind₀`, `Papers.«arxiv-2609.14349».hasZeroSym`:
  syntactic term constructors, structural induction, and zero-symbol occurrence predicate in
  `aiZeroLang`.
- `Papers.«arxiv-2609.14349».aiToZeroLHom`, `Papers.«arxiv-2609.14349».liftTerm`,
  `Papers.«arxiv-2609.14349».liftFinEq`, `Papers.«arxiv-2609.14349».liftZeroHom`,
  `Papers.«arxiv-2609.14349».liftZeroEmbedding`, `Papers.«arxiv-2609.14349».liftZeroEquiv`,
  `Papers.«arxiv-2609.14349».aiZeroAiAxioms`:
  language expansion morphism `addIdempSemiring →ᴸ aiZeroLang`, syntactic lifting of terms and
  finitary equations, zero-preserving homomorphism/embedding/isomorphism lifts, and lifted
  ai-semiring equational axioms.
- `Papers.«arxiv-2609.14349».wordZeroTerm`, `Papers.«arxiv-2609.14349».suppVars`,
  `Papers.«arxiv-2609.14349».polyEval`, `Papers.«arxiv-2609.14349».polyTerm`,
  `Papers.«arxiv-2609.14349».polyZeroTerm`,
  `Papers.«arxiv-2609.14349».derives_polyZeroTerm_eq_of_forall_absorb`:
  word terms, variable support `\mathrm{var}(P)`, semantic polynomial evaluation, syntactic
  polynomial normal forms in `(+, *)` and `(+, *, 0)`, and syntactic equivalence of polynomial
  identities `P ≈ Q` with mutual single-monomial absorptions `P ≈ P + q` and `Q ≈ Q + p`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2609.14349`)
- `\label{sec:bases}`: expanded signature `(+, *, 0)`, zero-free polynomial normal forms `P`,
  variable set `\mathrm{var}(P)`, and decomposition of `P ≈ Q` into `P ≈ P + q` (`q ∈ Q`) and
  `Q ≈ Q + p` (`p ∈ P`).
- `\label{sec:zero}`: expansion/reduct bridge between `(+, *)` and `(+, *, 0)`.
-/

public section

universe u v

namespace Papers.arxiv_2609_14349

open FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### Part A: Expanded Signature `(+, *, 0)` and Language Lifting -/

/-- Function symbols for the expanded semiring signature `(+, *, 0)` with a zero constant. -/
inductive AiZeroFunc : ℕ → Type
  /-- Binary addition symbol `+`. -/ | add : AiZeroFunc 2
  /-- Binary multiplication symbol `*`. -/ | mul : AiZeroFunc 2
  /-- Nullary constant symbol `0`. -/ | zero : AiZeroFunc 0
  deriving DecidableEq

/-- First-order algebraic language of semirings with zero in signature `(+, *, 0)`. -/
@[expose] def aiZeroLang : Language.{0, 0} :=
  { Functions := AiZeroFunc, Relations := fun _ ↦ Empty }
theorem aiZeroLang_def :
    aiZeroLang = { Functions := AiZeroFunc, Relations := fun _ ↦ Empty } := (rfl)

/-- `aiZeroLang` is an algebraic language (having no relation symbols). -/
instance instIsAlgebraicAiZeroLang : aiZeroLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)
/-- Decidable equality on `n`-ary function symbols of `aiZeroLang`. -/
instance instDecidableEqAiZeroLangFunctions (n : ℕ) :
    DecidableEq (aiZeroLang.Functions n) := inferInstanceAs (DecidableEq (AiZeroFunc n))

/-- Binary addition symbol typed as `aiZeroLang.Functions 2`. -/
abbrev aiZeroAddFunc : aiZeroLang.Functions 2 := AiZeroFunc.add
/-- Binary multiplication symbol typed as `aiZeroLang.Functions 2`. -/
abbrev aiZeroMulFunc : aiZeroLang.Functions 2 := AiZeroFunc.mul
/-- Nullary zero symbol typed as `aiZeroLang.Functions 0`. -/
abbrev aiZeroZeroFunc : aiZeroLang.Functions 0 := AiZeroFunc.zero

/-- Compatibility predicate linking `+`, `*`, and `0` with an `aiZeroLang.Structure`. -/
class CompatibleAiZero (S : Type*) [Add S] [Mul S] [Zero S]
    [aiZeroLang.Structure S] : Prop where
  /-- Interpretation of `aiZeroAddFunc` agrees with `+`. -/
  funMap_add (x : Fin 2 → S) : Structure.funMap aiZeroAddFunc x = x 0 + x 1
  /-- Interpretation of `aiZeroMulFunc` agrees with `*`. -/
  funMap_mul (x : Fin 2 → S) : Structure.funMap aiZeroMulFunc x = x 0 * x 1
  /-- Interpretation of `aiZeroZeroFunc` agrees with `0`. -/
  funMap_zero (x : Fin 0 → S) : Structure.funMap aiZeroZeroFunc x = 0

attribute [local simp, local grind =] CompatibleAiZero.funMap_add
  CompatibleAiZero.funMap_mul CompatibleAiZero.funMap_zero

/-- Canonical `aiZeroLang.Structure` on any `AddIdempSemiring` equipped with `Zero`
(low priority). -/
instance (priority := 100) toAiZeroStructure {S : Type*} [AddIdempSemiring S] [Zero S] :
    aiZeroLang.Structure S where
  funMap | .add, x => x 0 + x 1 | .mul, x => x 0 * x 1 | .zero, _ => 0
  RelMap r _ := r.elim

/-- `toAiZeroStructure` is compatible with the carrier's `+`, `*`, and `0` operations. -/
instance (priority := 100) instCompatibleToAiZeroStructure {S : Type*}
    [AddIdempSemiring S] [Zero S] : CompatibleAiZero S :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma fin0_eta {γ : Type*} (x : Fin 0 → γ) : x = Fin.elim0 := funext fun i ↦ i.elim0
private lemma fin2_eta {γ : Type*} (x : Fin 2 → γ) : x = ![x 0, x 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- Nullary zero constant term `0` in `aiZeroLang`. -/
def zeroTerm {α : Type*} : aiZeroLang.Term α := Term.func aiZeroZeroFunc Fin.elim0
theorem zeroTerm_def {α : Type*} :
    (zeroTerm : aiZeroLang.Term α) = Term.func aiZeroZeroFunc Fin.elim0 := (rfl)

/-- Binary addition term constructor `t₁ + t₂` in `aiZeroLang`. -/
def addTerm₀ {α : Type*} (t₁ t₂ : aiZeroLang.Term α) : aiZeroLang.Term α :=
  Term.func aiZeroAddFunc ![t₁, t₂]
theorem addTerm₀_def {α : Type*} (t₁ t₂ : aiZeroLang.Term α) :
    addTerm₀ t₁ t₂ = Term.func aiZeroAddFunc ![t₁, t₂] := (rfl)

/-- Binary multiplication term constructor `t₁ * t₂` in `aiZeroLang`. -/
def mulTerm₀ {α : Type*} (t₁ t₂ : aiZeroLang.Term α) : aiZeroLang.Term α :=
  Term.func aiZeroMulFunc ![t₁, t₂]
theorem mulTerm₀_def {α : Type*} (t₁ t₂ : aiZeroLang.Term α) :
    mulTerm₀ t₁ t₂ = Term.func aiZeroMulFunc ![t₁, t₂] := (rfl)

private lemma func_zero_eq_zeroTerm {α : Type*} (ts : Fin 0 → aiZeroLang.Term α) :
    Term.func aiZeroZeroFunc ts = zeroTerm := by rw [zeroTerm_def, ← fin0_eta ts]
private lemma func_add_eq_addTerm₀ {α : Type*} (ts : Fin 2 → aiZeroLang.Term α) :
    Term.func aiZeroAddFunc ts = addTerm₀ (ts 0) (ts 1) := by rw [addTerm₀_def, ← fin2_eta ts]
private lemma func_mul_eq_mulTerm₀ {α : Type*} (ts : Fin 2 → aiZeroLang.Term α) :
    Term.func aiZeroMulFunc ts = mulTerm₀ (ts 0) (ts 1) := by rw [mulTerm₀_def, ← fin2_eta ts]

/-- Structural induction principle for `aiZeroLang.Term α` via `var`, `zeroTerm`, `addTerm₀`,
and `mulTerm₀`. -/
theorem term_ind₀ {α : Type*} {P : aiZeroLang.Term α → Prop} (var : ∀ a, P (.var a))
    (zero : P zeroTerm) (add : ∀ t₁ t₂, P t₁ → P t₂ → P (addTerm₀ t₁ t₂))
    (mul : ∀ t₁ t₂, P t₁ → P t₂ → P (mulTerm₀ t₁ t₂)) (t : aiZeroLang.Term α) : P t := by
  induction t with
  | var a => exact var a
  | func f ts ih =>
    cases f with
    | add =>
      change P (Term.func aiZeroAddFunc ts); rw [func_add_eq_addTerm₀]
      exact add (ts 0) (ts 1) (ih 0) (ih 1)
    | mul =>
      change P (Term.func aiZeroMulFunc ts); rw [func_mul_eq_mulTerm₀]
      exact mul (ts 0) (ts 1) (ih 0) (ih 1)
    | zero => change P (Term.func aiZeroZeroFunc ts); rw [func_zero_eq_zeroTerm]; exact zero

/-- Positive power term constructor `powSuccTerm₀ t n` representing `t^(n+1)` (`n : ℕ`) in
`aiZeroLang`. -/
def powSuccTerm₀ {α : Type*} (t : aiZeroLang.Term α) : ℕ → aiZeroLang.Term α
  | 0 => t | n + 1 => mulTerm₀ (powSuccTerm₀ t n) t
theorem powSuccTerm₀_def {α : Type*} (t : aiZeroLang.Term α) :
    powSuccTerm₀ t = fun n ↦ match n with | 0 => t | n + 1 => mulTerm₀ (powSuccTerm₀ t n) t := by
  ext (_ | _) <;> rfl
@[simp, grind =] theorem powSuccTerm₀_zero {α : Type*} (t : aiZeroLang.Term α) :
    powSuccTerm₀ t 0 = t := (rfl)
@[simp, grind =] theorem powSuccTerm₀_succ {α : Type*} (t : aiZeroLang.Term α) (n : ℕ) :
    powSuccTerm₀ t (n + 1) = mulTerm₀ (powSuccTerm₀ t n) t := (rfl)

@[simp, grind =] theorem realize_zeroTerm {S α : Type*} [Add S] [Mul S] [Zero S]
    [aiZeroLang.Structure S] [CompatibleAiZero S] (v : α → S) :
    (zeroTerm : aiZeroLang.Term α).realize v = 0 := by simp [zeroTerm_def]
@[simp, grind =] theorem realize_addTerm₀ {S α : Type*} [Add S] [Mul S] [Zero S]
    [aiZeroLang.Structure S] [CompatibleAiZero S] (t₁ t₂ : aiZeroLang.Term α) (v : α → S) :
    (addTerm₀ t₁ t₂).realize v = t₁.realize v + t₂.realize v := by simp [addTerm₀_def]
@[simp, grind =] theorem realize_mulTerm₀ {S α : Type*} [Add S] [Mul S] [Zero S]
    [aiZeroLang.Structure S] [CompatibleAiZero S] (t₁ t₂ : aiZeroLang.Term α) (v : α → S) :
    (mulTerm₀ t₁ t₂).realize v = t₁.realize v * t₂.realize v := by simp [mulTerm₀_def]
@[simp, grind =] theorem realize_powSuccTerm₀ {S α : Type*} [Add S] [Mul S] [Zero S]
    [aiZeroLang.Structure S] [CompatibleAiZero S] (t : aiZeroLang.Term α) (n : ℕ) (v : α → S) :
    (powSuccTerm₀ t n).realize v = powSucc (t.realize v) n := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp, grind =] theorem subst_zeroTerm {α β : Type*} (σ : α → aiZeroLang.Term β) :
    (zeroTerm : aiZeroLang.Term α).subst σ = zeroTerm :=
  congrArg (Term.func aiZeroZeroFunc) (fin0_eta _)
@[simp, grind =] theorem subst_addTerm₀ {α β : Type*} (t₁ t₂ : aiZeroLang.Term α)
    (σ : α → aiZeroLang.Term β) :
    (addTerm₀ t₁ t₂).subst σ = addTerm₀ (t₁.subst σ) (t₂.subst σ) :=
  congrArg (Term.func aiZeroAddFunc) (fin2_eta _)
@[simp, grind =] theorem subst_mulTerm₀ {α β : Type*} (t₁ t₂ : aiZeroLang.Term α)
    (σ : α → aiZeroLang.Term β) :
    (mulTerm₀ t₁ t₂).subst σ = mulTerm₀ (t₁.subst σ) (t₂.subst σ) :=
  congrArg (Term.func aiZeroMulFunc) (fin2_eta _)
@[simp, grind =] theorem subst_powSuccTerm₀ {α β : Type*} (t : aiZeroLang.Term α) (n : ℕ)
    (σ : α → aiZeroLang.Term β) :
    (powSuccTerm₀ t n).subst σ = powSuccTerm₀ (t.subst σ) n := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp, grind =] theorem relabel_zeroTerm {α β : Type*} (g : α → β) :
    (zeroTerm : aiZeroLang.Term α).relabel g = zeroTerm :=
  congrArg (Term.func aiZeroZeroFunc) (fin0_eta _)
@[simp, grind =] theorem relabel_addTerm₀ {α β : Type*} (t₁ t₂ : aiZeroLang.Term α) (g : α → β) :
    (addTerm₀ t₁ t₂).relabel g = addTerm₀ (t₁.relabel g) (t₂.relabel g) :=
  congrArg (Term.func aiZeroAddFunc) (fin2_eta _)
@[simp, grind =] theorem relabel_mulTerm₀ {α β : Type*} (t₁ t₂ : aiZeroLang.Term α) (g : α → β) :
    (mulTerm₀ t₁ t₂).relabel g = mulTerm₀ (t₁.relabel g) (t₂.relabel g) :=
  congrArg (Term.func aiZeroMulFunc) (fin2_eta _)
@[simp, grind =] theorem relabel_powSuccTerm₀ {α β : Type*} (t : aiZeroLang.Term α) (n : ℕ)
    (g : α → β) : (powSuccTerm₀ t n).relabel g = powSuccTerm₀ (t.relabel g) n := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp, grind =] theorem varFinset_zeroTerm {α : Type*} [DecidableEq α] :
    (zeroTerm : aiZeroLang.Term α).varFinset = ∅ := by ext; simp [zeroTerm_def]
@[simp, grind =] theorem varFinset_addTerm₀ {α : Type*} [DecidableEq α]
    (t₁ t₂ : aiZeroLang.Term α) : (addTerm₀ t₁ t₂).varFinset = t₁.varFinset ∪ t₂.varFinset := by
  ext; simp [addTerm₀_def, Fin.exists_fin_two]
@[simp, grind =] theorem varFinset_mulTerm₀ {α : Type*} [DecidableEq α]
    (t₁ t₂ : aiZeroLang.Term α) : (mulTerm₀ t₁ t₂).varFinset = t₁.varFinset ∪ t₂.varFinset := by
  ext; simp [mulTerm₀_def, Fin.exists_fin_two]
@[simp, grind =] theorem varFinset_powSuccTerm₀ {α : Type*} [DecidableEq α]
    (t : aiZeroLang.Term α) (n : ℕ) : (powSuccTerm₀ t n).varFinset = t.varFinset := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

/-- Compatibility of `Derives` with `addTerm₀`. -/
theorem derives_addTerm₀ {E : Set aiZeroLang.FinEquation} {α : Type*}
    {t₁ t₂ s₁ s₂ : aiZeroLang.Term α} (h₁ : Derives E t₁ s₁) (h₂ : Derives E t₂ s₂) :
    Derives E (addTerm₀ t₁ t₂) (addTerm₀ s₁ s₂) :=
  Derives.func aiZeroAddFunc fun i ↦ by fin_cases i <;> [exact h₁; exact h₂]
/-- Compatibility of `Derives` with `mulTerm₀`. -/
theorem derives_mulTerm₀ {E : Set aiZeroLang.FinEquation} {α : Type*}
    {t₁ t₂ s₁ s₂ : aiZeroLang.Term α} (h₁ : Derives E t₁ s₁) (h₂ : Derives E t₂ s₂) :
    Derives E (mulTerm₀ t₁ t₂) (mulTerm₀ s₁ s₂) :=
  Derives.func aiZeroMulFunc fun i ↦ by fin_cases i <;> [exact h₁; exact h₂]
/-- Compatibility of `Derives` with `powSuccTerm₀`. -/
theorem derives_powSuccTerm₀ {E : Set aiZeroLang.FinEquation} {α : Type*}
    {t s : aiZeroLang.Term α} (h : Derives E t s) (n : ℕ) :
    Derives E (powSuccTerm₀ t n) (powSuccTerm₀ s n) := by
  induction n with | zero => exact h | succ _ ih => exact derives_mulTerm₀ ih h

/-- Predicate asserting that an `aiZeroLang`-term contains at least one occurrence of `0`. -/
def hasZeroSym {α : Type*} : aiZeroLang.Term α → Prop
  | .var _ => False
  | .func .add ts => hasZeroSym (ts 0) ∨ hasZeroSym (ts 1)
  | .func .mul ts => hasZeroSym (ts 0) ∨ hasZeroSym (ts 1)
  | .func .zero _ => True

@[simp] theorem hasZeroSym_var {α : Type*} (a : α) :
    ¬ hasZeroSym (.var a : aiZeroLang.Term α) := id
@[simp] theorem hasZeroSym_zeroTerm {α : Type*} :
    hasZeroSym (zeroTerm : aiZeroLang.Term α) := trivial
@[simp, grind =] theorem hasZeroSym_addTerm₀ {α : Type*} (t₁ t₂ : aiZeroLang.Term α) :
    hasZeroSym (addTerm₀ t₁ t₂) ↔ hasZeroSym t₁ ∨ hasZeroSym t₂ := Iff.rfl
@[simp, grind =] theorem hasZeroSym_mulTerm₀ {α : Type*} (t₁ t₂ : aiZeroLang.Term α) :
    hasZeroSym (mulTerm₀ t₁ t₂) ↔ hasZeroSym t₁ ∨ hasZeroSym t₂ := Iff.rfl
@[simp, grind =] theorem hasZeroSym_powSuccTerm₀ {α : Type*} (t : aiZeroLang.Term α) (n : ℕ) :
    hasZeroSym (powSuccTerm₀ t n) ↔ hasZeroSym t := by
  induction n with | zero => rfl | succ _ ih => simp [ih]
@[simp, grind =] theorem hasZeroSym_relabel {α β : Type*} (t : aiZeroLang.Term α) (g : α → β) :
    hasZeroSym (t.relabel g) ↔ hasZeroSym t := by
  induction t using term_ind₀ with
  | var _ => rfl | zero => simp | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma or_exists_mem_union {α : Type*} [DecidableEq α] {P₁ P₂ : Prop} {s₁ s₂ : Finset α}
    {Q : α → Prop} : ((P₁ ∨ ∃ a ∈ s₁, Q a) ∨ (P₂ ∨ ∃ a ∈ s₂, Q a)) ↔
      (P₁ ∨ P₂) ∨ ∃ a ∈ s₁ ∪ s₂, Q a := by
  simp only [Finset.mem_union, or_and_right, exists_or]; exact or_or_or_comm

/-- Characterizes `hasZeroSym` on `t.subst σ` via `hasZeroSym t` and `t.varFinset`. -/
theorem hasZeroSym_subst_iff {α β : Type*} [DecidableEq α] (t : aiZeroLang.Term α)
    (σ : α → aiZeroLang.Term β) :
    hasZeroSym (t.subst σ) ↔ hasZeroSym t ∨ ∃ a ∈ t.varFinset, hasZeroSym (σ a) := by
  induction t using term_ind₀ with
  | var _ => simp | zero => simp
  | add _ _ ih₁ ih₂ =>
    rw [subst_addTerm₀, hasZeroSym_addTerm₀, hasZeroSym_addTerm₀, varFinset_addTerm₀, ih₁, ih₂]
    exact or_exists_mem_union
  | mul _ _ ih₁ ih₂ =>
    rw [subst_mulTerm₀, hasZeroSym_mulTerm₀, hasZeroSym_mulTerm₀, varFinset_mulTerm₀, ih₁, ih₂]
    exact or_exists_mem_union

/-- Substituting zero-free terms preserves `hasZeroSym` unchanged. -/
theorem hasZeroSym_subst_of_forall_not {α β : Type*} (t : aiZeroLang.Term α)
    {σ : α → aiZeroLang.Term β} (hσ : ∀ a, ¬ hasZeroSym (σ a)) :
    hasZeroSym (t.subst σ) ↔ hasZeroSym t := by
  classical rw [hasZeroSym_subst_iff]; simp [hσ]

/-- Canonical language morphism `addIdempSemiring →ᴸ aiZeroLang` embedding `(+, *)` into
`(+, *, 0)`. -/
def aiToZeroLHom : addIdempSemiring →ᴸ aiZeroLang where
  onFunction | _, .add => aiZeroAddFunc | _, .mul => aiZeroMulFunc
  onRelation _ r := r.elim

/-- `aiToZeroLHom` is an expansion on every `AddIdempSemiring` equipped with `Zero`. -/
instance instIsExpansionOnAiToZero {S : Type*} [AddIdempSemiring S] [Zero S] :
    aiToZeroLHom.IsExpansionOn S where
  map_onFunction := fun {_} f _ ↦ by cases f <;> rfl
  map_onRelation := fun {_} r _ ↦ r.elim

/-- Lift a constant-free `addIdempSemiring`-term to `aiZeroLang` along `aiToZeroLHom`. -/
def liftTerm {α : Type*} (t : addIdempSemiring.Term α) : aiZeroLang.Term α :=
  aiToZeroLHom.onTerm t
theorem liftTerm_def {α : Type*} (t : addIdempSemiring.Term α) :
    liftTerm t = aiToZeroLHom.onTerm t := (rfl)

@[simp, grind =] theorem liftTerm_var {α : Type*} (a : α) :
    liftTerm (.var a : addIdempSemiring.Term α) = .var a := (rfl)
@[simp, grind =] theorem liftTerm_addTerm {α : Type*} (t₁ t₂ : addIdempSemiring.Term α) :
    liftTerm (addTerm t₁ t₂) = addTerm₀ (liftTerm t₁) (liftTerm t₂) := by
  change Term.func aiZeroAddFunc (liftTerm ∘ ![t₁, t₂]) = addTerm₀ (liftTerm t₁) (liftTerm t₂)
  rw [addTerm₀_def]; exact congrArg (Term.func aiZeroAddFunc) (fin2_eta _)
@[simp, grind =] theorem liftTerm_mulTerm {α : Type*} (t₁ t₂ : addIdempSemiring.Term α) :
    liftTerm (mulTerm t₁ t₂) = mulTerm₀ (liftTerm t₁) (liftTerm t₂) := by
  change Term.func aiZeroMulFunc (liftTerm ∘ ![t₁, t₂]) = mulTerm₀ (liftTerm t₁) (liftTerm t₂)
  rw [mulTerm₀_def]; exact congrArg (Term.func aiZeroMulFunc) (fin2_eta _)
@[simp, grind =] theorem liftTerm_powSuccTerm {α : Type*} (t : addIdempSemiring.Term α) (n : ℕ) :
    liftTerm (powSuccTerm t n) = powSuccTerm₀ (liftTerm t) n := by
  induction n with | zero => rfl | succ _ ih => simp [ih]
@[simp, grind =] theorem liftTerm_subst {α β : Type*} (t : addIdempSemiring.Term α)
    (σ : α → addIdempSemiring.Term β) :
    liftTerm (t.subst σ) = (liftTerm t).subst (fun a ↦ liftTerm (σ a)) :=
  aiToZeroLHom.onTerm_subst t σ
@[simp, grind =] theorem liftTerm_relabel {α β : Type*} (t : addIdempSemiring.Term α)
    (g : α → β) : liftTerm (t.relabel g) = (liftTerm t).relabel g :=
  aiToZeroLHom.onTerm_relabel g t
@[simp, grind =] theorem liftTerm_varFinset {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) : (liftTerm t).varFinset = t.varFinset := by
  induction t using term_ind with
  | var _ => rfl | add _ _ ih₁ ih₂ => simp [ih₁, ih₂] | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- `liftTerm` is injective on `addIdempSemiring.Term α`. -/
theorem liftTerm_injective {α : Type*} : Function.Injective (liftTerm (α := α)) := by
  intro t₁; induction t₁ using term_ind with
  | var a =>
    intro t₂ h; induction t₂ using term_ind with
    | var b => exact congrArg Term.var (Term.var.inj h)
    | add _ _ _ _ => rw [liftTerm_var, liftTerm_addTerm, addTerm₀_def] at h; cases h
    | mul _ _ _ _ => rw [liftTerm_var, liftTerm_mulTerm, mulTerm₀_def] at h; cases h
  | add s₁ s₂ ih₁ ih₂ =>
    intro t₂ h; induction t₂ using term_ind with
    | var _ => rw [liftTerm_addTerm, liftTerm_var, addTerm₀_def] at h; cases h
    | add u₁ u₂ _ _ =>
      rw [liftTerm_addTerm, liftTerm_addTerm, addTerm₀_def, addTerm₀_def] at h
      have hts := eq_of_heq (Term.func.inj h).2.2
      rw [ih₁ (congrFun hts 0), ih₂ (congrFun hts 1)]
    | mul _ _ _ _ =>
      rw [liftTerm_addTerm, liftTerm_mulTerm, addTerm₀_def, mulTerm₀_def] at h; cases h
  | mul s₁ s₂ ih₁ ih₂ =>
    intro t₂ h; induction t₂ using term_ind with
    | var _ => rw [liftTerm_mulTerm, liftTerm_var, mulTerm₀_def] at h; cases h
    | add _ _ _ _ =>
      rw [liftTerm_mulTerm, liftTerm_addTerm, mulTerm₀_def, addTerm₀_def] at h; cases h
    | mul u₁ u₂ _ _ =>
      rw [liftTerm_mulTerm, liftTerm_mulTerm, mulTerm₀_def, mulTerm₀_def] at h
      have hts := eq_of_heq (Term.func.inj h).2.2
      rw [ih₁ (congrFun hts 0), ih₂ (congrFun hts 1)]

/-- Every lifted `addIdempSemiring`-term has no occurrences of `0`. -/
@[simp] theorem hasZeroSym_liftTerm {α : Type*} (t : addIdempSemiring.Term α) :
    ¬ hasZeroSym (liftTerm t) := by
  induction t using term_ind with
  | var _ => simp | add _ _ ih₁ ih₂ => simp [ih₁, ih₂] | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Every `aiZeroLang`-term without occurrences of `0` is the lift of an `addIdempSemiring`-term. -/
theorem exists_eq_liftTerm_of_not_hasZeroSym {α : Type*} {t : aiZeroLang.Term α}
    (ht : ¬ hasZeroSym t) : ∃ s : addIdempSemiring.Term α, t = liftTerm s := by
  induction t using term_ind₀ with
  | var a => exact ⟨.var a, rfl⟩
  | zero => exact (ht hasZeroSym_zeroTerm).elim
  | add t₁ t₂ ih₁ ih₂ =>
    rw [hasZeroSym_addTerm₀, not_or] at ht
    rcases ih₁ ht.1 with ⟨s₁, rfl⟩; rcases ih₂ ht.2 with ⟨s₂, rfl⟩
    exact ⟨addTerm s₁ s₂, (liftTerm_addTerm s₁ s₂).symm⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [hasZeroSym_mulTerm₀, not_or] at ht
    rcases ih₁ ht.1 with ⟨s₁, rfl⟩; rcases ih₂ ht.2 with ⟨s₂, rfl⟩
    exact ⟨mulTerm s₁ s₂, (liftTerm_mulTerm s₁ s₂).symm⟩

/-- An `aiZeroLang`-term lacks `0` if and only if it lies in the range of `liftTerm`. -/
theorem not_hasZeroSym_iff_exists_liftTerm {α : Type*} (t : aiZeroLang.Term α) :
    ¬ hasZeroSym t ↔ ∃ s : addIdempSemiring.Term α, t = liftTerm s :=
  ⟨exists_eq_liftTerm_of_not_hasZeroSym, fun ⟨s, hs⟩ ↦ hs ▸ hasZeroSym_liftTerm s⟩

/-- Lift a finitary `addIdempSemiring`-equation to `aiZeroLang`. -/
@[expose] def liftFinEq (e : addIdempSemiring.FinEquation) : aiZeroLang.FinEquation :=
  ⟨e.1, liftTerm e.2.1, liftTerm e.2.2⟩
theorem liftFinEq_def (e : addIdempSemiring.FinEquation) :
    liftFinEq e = ⟨e.1, liftTerm e.2.1, liftTerm e.2.2⟩ := (rfl)
@[simp, grind =] theorem liftFinEq_fst (e : addIdempSemiring.FinEquation) :
    (liftFinEq e).1 = e.1 := (rfl)
@[simp, grind =] theorem liftFinEq_lhs (e : addIdempSemiring.FinEquation) :
    (liftFinEq e).2.1 = liftTerm e.2.1 := (rfl)
@[simp, grind =] theorem liftFinEq_rhs (e : addIdempSemiring.FinEquation) :
    (liftFinEq e).2.2 = liftTerm e.2.2 := (rfl)

/-- `liftFinEq` is injective on finitary equations. -/
theorem liftFinEq_injective : Function.Injective liftFinEq := by
  rintro ⟨n₁, s₁, t₁⟩ ⟨n₂, s₂, t₂⟩ h
  have hn : n₁ = n₂ := congrArg Sigma.fst h; subst hn
  have hp : (liftTerm s₁, liftTerm t₁) = (liftTerm s₂, liftTerm t₂) :=
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact congrArg (Sigma.mk n₁) (Prod.ext (liftTerm_injective (congrArg Prod.fst hp))
    (liftTerm_injective (congrArg Prod.snd hp)))

/-- Realizing a lifted term in any `AddIdempSemiring` with `Zero` agrees with its constant-free
realization. -/
@[simp, grind =] theorem realize_liftTerm {S α : Type*} [AddIdempSemiring S] [Zero S]
    (t : addIdempSemiring.Term α) (v : α → S) :
    (liftTerm t).realize v = t.realize v := aiToZeroLHom.realize_onTerm t v

/-- Equation satisfaction of lifted terms in `(+, *, 0)` coincides with satisfaction in `(+, *)`. -/
theorem satisfiesEquation_liftTerm_iff {S α : Type*} [AddIdempSemiring S] [Zero S]
    (t₁ t₂ : addIdempSemiring.Term α) :
    SatisfiesEquation (L := aiZeroLang) S (liftTerm t₁) (liftTerm t₂) ↔
      SatisfiesEquation (L := addIdempSemiring) S t₁ t₂ := by
  simp [satisfiesEquation_iff]

theorem mem_finEqTheory_liftFinEq_iff {S : Type*} [AddIdempSemiring S] [Zero S]
    (e : addIdempSemiring.FinEquation) :
    liftFinEq e ∈ finEqTheory aiZeroLang S ↔ e ∈ finEqTheory addIdempSemiring S :=
  mem_finEqTheory_iff.trans ((satisfiesEquation_liftTerm_iff e.2.1 e.2.2).trans
    mem_finEqTheory_iff.symm)

/-- Syntactic derivations in `addIdempSemiring` push forward along `liftFinEq` and `liftTerm`. -/
theorem derives_liftTerm_of_derives {E : Set addIdempSemiring.FinEquation} {α : Type*}
    {t₁ t₂ : addIdempSemiring.Term α} (h : Derives E t₁ t₂) :
    Derives (liftFinEq '' E) (liftTerm t₁) (liftTerm t₂) := by
  induction h with
  | @of_mem n s t he σ =>
    rw [liftTerm_subst, liftTerm_subst]
    exact Derives.of_mem (Set.mem_image_of_mem liftFinEq he) (fun i ↦ liftTerm (σ i))
  | refl t => exact Derives.refl (liftTerm t)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @func n f ts₁ ts₂ _ ih =>
    cases f with
    | add =>
      rw [show Term.func addIdempAddFunc ts₁ = addTerm (ts₁ 0) (ts₁ 1) by
            rw [addTerm_def, ← fin2_eta ts₁],
          show Term.func addIdempAddFunc ts₂ = addTerm (ts₂ 0) (ts₂ 1) by
            rw [addTerm_def, ← fin2_eta ts₂],
          liftTerm_addTerm, liftTerm_addTerm]
      exact derives_addTerm₀ (ih 0) (ih 1)
    | mul =>
      rw [show Term.func addIdempMulFunc ts₁ = mulTerm (ts₁ 0) (ts₁ 1) by
            rw [mulTerm_def, ← fin2_eta ts₁],
          show Term.func addIdempMulFunc ts₂ = mulTerm (ts₂ 0) (ts₂ 1) by
            rw [mulTerm_def, ← fin2_eta ts₂],
          liftTerm_mulTerm, liftTerm_mulTerm]
      exact derives_mulTerm₀ (ih 0) (ih 1)

/-- Lift an `addIdempSemiring`-homomorphism preserving `0` to an `aiZeroLang`-homomorphism. -/
def liftZeroHom {S T : Type*} [AddIdempSemiring S] [Zero S] [AddIdempSemiring T] [Zero T]
    (f : S →[addIdempSemiring] T) (hf0 : f 0 = 0) : S →[aiZeroLang] T where
  toFun := f
  map_fun' := fun {_} g xs ↦ by
    cases g <;> [exact f.map_fun addIdempAddFunc xs; exact f.map_fun addIdempMulFunc xs; exact hf0]
  map_rel' := fun {_} r _ ↦ Empty.elim r
theorem liftZeroHom_def {S T : Type*} [AddIdempSemiring S] [Zero S] [AddIdempSemiring T] [Zero T]
    (f : S →[addIdempSemiring] T) (hf0 : f 0 = 0) : (liftZeroHom f hf0).toFun = f := (rfl)
@[simp, grind =] theorem liftZeroHom_apply {S T : Type*} [AddIdempSemiring S] [Zero S]
    [AddIdempSemiring T] [Zero T] (f : S →[addIdempSemiring] T) (hf0 : f 0 = 0) (a : S) :
    liftZeroHom f hf0 a = f a := (rfl)

/-- Lift an `addIdempSemiring`-embedding preserving `0` to an `aiZeroLang`-embedding. -/
def liftZeroEmbedding {S T : Type*} [AddIdempSemiring S] [Zero S] [AddIdempSemiring T] [Zero T]
    (e : S ↪[addIdempSemiring] T) (he0 : e 0 = 0) : S ↪[aiZeroLang] T where
  toEmbedding := e.toEmbedding
  map_fun' := fun {_} g xs ↦ by
    cases g <;> [exact e.map_fun addIdempAddFunc xs; exact e.map_fun addIdempMulFunc xs; exact he0]
  map_rel' := fun {_} r _ ↦ Empty.elim r
theorem liftZeroEmbedding_def {S T : Type*} [AddIdempSemiring S] [Zero S]
    [AddIdempSemiring T] [Zero T] (e : S ↪[addIdempSemiring] T) (he0 : e 0 = 0) :
    (liftZeroEmbedding e he0).toEmbedding = e.toEmbedding := (rfl)
@[simp, grind =] theorem liftZeroEmbedding_apply {S T : Type*} [AddIdempSemiring S] [Zero S]
    [AddIdempSemiring T] [Zero T] (e : S ↪[addIdempSemiring] T) (he0 : e 0 = 0) (a : S) :
    liftZeroEmbedding e he0 a = e a := (rfl)

/-- Lift an `addIdempSemiring`-isomorphism preserving `0` to an `aiZeroLang`-isomorphism. -/
def liftZeroEquiv {S T : Type*} [AddIdempSemiring S] [Zero S] [AddIdempSemiring T] [Zero T]
    (e : S ≃[addIdempSemiring] T) (he0 : e 0 = 0) : S ≃[aiZeroLang] T where
  toEquiv := e.toEquiv
  map_fun' := fun {_} g xs ↦ by
    cases g <;> [exact e.map_fun addIdempAddFunc xs; exact e.map_fun addIdempMulFunc xs; exact he0]
  map_rel' := fun {_} r _ ↦ Empty.elim r
theorem liftZeroEquiv_def {S T : Type*} [AddIdempSemiring S] [Zero S]
    [AddIdempSemiring T] [Zero T] (e : S ≃[addIdempSemiring] T) (he0 : e 0 = 0) :
    (liftZeroEquiv e he0).toEquiv = e.toEquiv := (rfl)
@[simp, grind =] theorem liftZeroEquiv_apply {S T : Type*} [AddIdempSemiring S] [Zero S]
    [AddIdempSemiring T] [Zero T] (e : S ≃[addIdempSemiring] T) (he0 : e 0 = 0) (a : S) :
    liftZeroEquiv e he0 a = e a := (rfl)
@[simp, grind =] theorem liftZeroEquiv_symm_apply {S T : Type*} [AddIdempSemiring S] [Zero S]
    [AddIdempSemiring T] [Zero T] (e : S ≃[addIdempSemiring] T) (he0 : e 0 = 0) (b : T) :
    (liftZeroEquiv e he0).symm b = e.symm b := (rfl)

/-- The six finitary ai-semiring equational axioms lifted into `aiZeroLang`. -/
def aiZeroAiAxioms : Finset aiZeroLang.FinEquation :=
  AddIdempSemiring.aiAxioms.image liftFinEq
theorem aiZeroAiAxioms_def :
    aiZeroAiAxioms = AddIdempSemiring.aiAxioms.image liftFinEq := (rfl)
theorem coe_aiZeroAiAxioms :
    (aiZeroAiAxioms : Set aiZeroLang.FinEquation) =
      liftFinEq '' (AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) :=
  Finset.coe_image
theorem mem_aiZeroAiAxioms_of_axiom (ax : AiEquationalAxiom) :
    liftFinEq ax.toFinEquation ∈ aiZeroAiAxioms :=
  Finset.mem_image_of_mem liftFinEq (mem_aiAxioms_of_axiom ax)

theorem satisfies_aiZeroAiAxioms {S : Type*} [AddIdempSemiring S] [Zero S] :
    ∀ e ∈ aiZeroAiAxioms, SatisfiesEquation S e.2.1 e.2.2 := by
  intro e he; rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
  exact (satisfiesEquation_liftTerm_iff d.2.1 d.2.2).mpr (satisfies_aiAxioms d hd)

theorem aiZeroAiAxioms_subset_finEqTheory {S : Type*} [AddIdempSemiring S] [Zero S] :
    (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ finEqTheory aiZeroLang S :=
  fun e he ↦ mem_finEqTheory_iff.mpr (satisfies_aiZeroAiAxioms e (Finset.mem_coe.mp he))

theorem derives_aiZeroAiAxioms_of_derives_aiAxioms {α : Type*}
    {t₁ t₂ : addIdempSemiring.Term α}
    (h : Derives (AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) t₁ t₂) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation) (liftTerm t₁) (liftTerm t₂) :=
  coe_aiZeroAiAxioms ▸ derives_liftTerm_of_derives h

private lemma lift_aiAxioms_subst {α : Type*} {n : ℕ} {s t : addIdempSemiring.Term (Fin n)}
    (h : ∀ (T : Type) [AddIdempSemiring T], SatisfiesEquation T s t)
    (σ : Fin n → aiZeroLang.Term α) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ((liftTerm s).subst σ)
      ((liftTerm t).subst σ) :=
  (derives_aiZeroAiAxioms_of_derives_aiAxioms ((AddIdempSemiring.derives_aiAxioms_iff.{0}).mpr h)
    ).subst σ

theorem derives_aiZeroAiAxioms_add_assoc {α : Type*} (t₁ t₂ t₃ : aiZeroLang.Term α) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation)
      (addTerm₀ (addTerm₀ t₁ t₂) t₃) (addTerm₀ t₁ (addTerm₀ t₂ t₃)) := by
  simpa using lift_aiAxioms_subst (s := addTerm (addTerm (.var 0) (.var 1)) (.var 2))
    (t := addTerm (.var 0) (addTerm (.var 1) (.var 2))) (fun _ _ _ ↦ by simp [add_assoc])
    ![t₁, t₂, t₃]
theorem derives_aiZeroAiAxioms_add_comm {α : Type*} (t₁ t₂ : aiZeroLang.Term α) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation) (addTerm₀ t₁ t₂) (addTerm₀ t₂ t₁) := by
  simpa using lift_aiAxioms_subst (s := addTerm (.var 0) (.var 1))
    (t := addTerm (.var 1) (.var 0)) (fun _ _ _ ↦ by simp [add_comm]) ![t₁, t₂]
theorem derives_aiZeroAiAxioms_add_self {α : Type*} (t : aiZeroLang.Term α) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation) (addTerm₀ t t) t := by
  simpa using lift_aiAxioms_subst (s := addTerm (.var 0) (.var 0)) (t := .var 0)
    (fun _ _ _ ↦ by simp) ![t]
theorem derives_aiZeroAiAxioms_mul_assoc {α : Type*} (t₁ t₂ t₃ : aiZeroLang.Term α) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation)
      (mulTerm₀ (mulTerm₀ t₁ t₂) t₃) (mulTerm₀ t₁ (mulTerm₀ t₂ t₃)) := by
  simpa using lift_aiAxioms_subst (s := mulTerm (mulTerm (.var 0) (.var 1)) (.var 2))
    (t := mulTerm (.var 0) (mulTerm (.var 1) (.var 2))) (fun _ _ _ ↦ by simp [mul_assoc])
    ![t₁, t₂, t₃]
theorem derives_aiZeroAiAxioms_left_distrib {α : Type*} (t₁ t₂ t₃ : aiZeroLang.Term α) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation)
      (mulTerm₀ t₁ (addTerm₀ t₂ t₃)) (addTerm₀ (mulTerm₀ t₁ t₂) (mulTerm₀ t₁ t₃)) := by
  simpa using lift_aiAxioms_subst (s := mulTerm (.var 0) (addTerm (.var 1) (.var 2)))
    (t := addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 0) (.var 2)))
    (fun _ _ _ ↦ by simp [left_distrib]) ![t₁, t₂, t₃]
theorem derives_aiZeroAiAxioms_right_distrib {α : Type*} (t₁ t₂ t₃ : aiZeroLang.Term α) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation)
      (mulTerm₀ (addTerm₀ t₁ t₂) t₃) (addTerm₀ (mulTerm₀ t₁ t₃) (mulTerm₀ t₂ t₃)) := by
  simpa using lift_aiAxioms_subst (s := mulTerm (addTerm (.var 0) (.var 1)) (.var 2))
    (t := addTerm (mulTerm (.var 0) (.var 2)) (mulTerm (.var 1) (.var 2)))
    (fun _ _ _ ↦ by simp [right_distrib]) ![t₁, t₂, t₃]

/-! ### Part B: Word Terms and Polynomial (Monomial-Set) Normal Forms -/

/-- Syntactic term in `aiZeroLang` representing a nonempty word `w : FreeSemigroup α`. -/
def wordZeroTerm {α : Type*} (w : FreeSemigroup α) : aiZeroLang.Term α := liftTerm w.toTerm
theorem wordZeroTerm_def {α : Type*} (w : FreeSemigroup α) :
    wordZeroTerm w = liftTerm w.toTerm := (rfl)
@[simp, grind =] theorem wordZeroTerm_of {α : Type*} (a : α) :
    wordZeroTerm (FreeSemigroup.of a) = .var a := by simp [wordZeroTerm_def]
@[simp, grind =] theorem realize_wordZeroTerm {S α : Type*} [AddIdempSemiring S] [Zero S]
    (w : FreeSemigroup α) (v : α → S) :
    (wordZeroTerm w).realize v = FreeSemigroup.lift v w := by simp [wordZeroTerm_def]
@[simp, grind =] theorem varFinset_wordZeroTerm {α : Type*} [DecidableEq α]
    (w : FreeSemigroup α) : (wordZeroTerm w).varFinset = w.vars := by simp [wordZeroTerm_def]
@[simp] theorem hasZeroSym_wordZeroTerm {α : Type*} (w : FreeSemigroup α) :
    ¬ hasZeroSym (wordZeroTerm w) := by simp [wordZeroTerm_def]
theorem subst_liftTerm_wordZeroTerm {α β : Type*} (w : FreeSemigroup α)
    (σ : α → addIdempSemiring.Term β) :
    (wordZeroTerm w).subst (fun a ↦ liftTerm (σ a)) = liftTerm (w.toTerm.subst σ) := by
  rw [wordZeroTerm_def, liftTerm_subst]

private lemma relabel_foldl_mulTerm {α β : Type*} (g : α → β)
    (t : addIdempSemiring.Term α) (l : List α) :
    (l.foldl (fun acc a ↦ mulTerm acc (.var a)) t).relabel g =
      (l.map g).foldl (fun acc b ↦ mulTerm acc (.var b)) (t.relabel g) := by
  induction l generalizing t with
  | nil => rfl
  | cons a s ih => simp only [List.foldl_cons, List.map_cons, ih, relabel_mulTerm, Term.relabel]

private lemma freeSemigroup_map_mk {α β : Type*} (g : α → β) (a : α) (l : List α) :
    FreeSemigroup.map g ⟨a, l⟩ = ⟨g a, l.map g⟩ := by
  induction l generalizing a with
  | nil => exact FreeSemigroup.map_of g a
  | cons b s ih =>
    have hmul : (⟨a, b :: s⟩ : FreeSemigroup α) = FreeSemigroup.of a * ⟨b, s⟩ := rfl
    rw [hmul, map_mul, FreeSemigroup.map_of, ih b]; rfl

@[simp, grind =] theorem relabel_wordZeroTerm {α β : Type*} (w : FreeSemigroup α) (g : α → β) :
    (wordZeroTerm w).relabel g = wordZeroTerm (FreeSemigroup.map g w) := by
  rcases w with ⟨a, l⟩
  rw [wordZeroTerm_def, wordZeroTerm_def, ← liftTerm_relabel, freeSemigroup_map_mk,
    FreeSemigroup.toTerm_def, FreeSemigroup.toTerm_def, relabel_foldl_mulTerm]; rfl

/-- `aiZeroAiAxioms` derives `wordZeroTerm (u * v) ≈ mulTerm₀ (wordZeroTerm u) (wordZeroTerm v)`
for all nonempty words `u, v`. -/
theorem derives_aiZeroAiAxioms_wordZeroTerm_mul {α : Type u} (u v : FreeSemigroup α) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation)
      (wordZeroTerm (u * v)) (mulTerm₀ (wordZeroTerm u) (wordZeroTerm v)) := by
  rw [wordZeroTerm_def, wordZeroTerm_def, wordZeroTerm_def, ← liftTerm_mulTerm]
  exact derives_aiZeroAiAxioms_of_derives_aiAxioms derives_aiAxioms_toTerm_mul

/-- Substituting nonempty word terms `a ↦ wordZeroTerm (σ a)` into `wordZeroTerm w` is derivably
equivalent modulo `aiZeroAiAxioms` to `wordZeroTerm (FreeSemigroup.lift σ w)`. -/
theorem derives_aiZeroAiAxioms_subst_wordZeroTerm {α : Type u} {β : Type v}
    (w : FreeSemigroup α) (σ : α → FreeSemigroup β) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation)
      ((wordZeroTerm w).subst (fun a ↦ wordZeroTerm (σ a)))
      (wordZeroTerm (FreeSemigroup.lift σ w)) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp only [wordZeroTerm_of, Term.subst, FreeSemigroup.lift_of]; exact Derives.refl _
  | ih2 a y _ ihy =>
    have hmul := (derives_aiZeroAiAxioms_wordZeroTerm_mul (.of a) y).subst
      (fun x ↦ wordZeroTerm (σ x))
    rw [subst_mulTerm₀, wordZeroTerm_of, Term.subst] at hmul
    refine hmul.trans ((derives_mulTerm₀ (Derives.refl _) ihy).trans ?_)
    rw [FreeSemigroup.lift_of_mul]
    exact (derives_aiZeroAiAxioms_wordZeroTerm_mul (σ a) (FreeSemigroup.lift σ y)).symm

/-- Set of variables `\mathrm{var}(P)` occurring in a finite set of nonempty words `P`. -/
def suppVars {α : Type*} [DecidableEq α] (P : Finset (FreeSemigroup α)) : Finset α :=
  P.biUnion FreeSemigroup.vars
theorem suppVars_def {α : Type*} [DecidableEq α] (P : Finset (FreeSemigroup α)) :
    suppVars P = P.biUnion FreeSemigroup.vars := (rfl)
@[simp, grind =] theorem mem_suppVars_iff {α : Type*} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} {x : α} :
    x ∈ suppVars P ↔ ∃ w ∈ P, x ∈ w.vars := by simp [suppVars_def]
@[simp, grind =] theorem suppVars_empty {α : Type*} [DecidableEq α] :
    suppVars (∅ : Finset (FreeSemigroup α)) = ∅ := by simp [suppVars_def]
@[simp, grind =] theorem suppVars_singleton {α : Type*} [DecidableEq α] (w : FreeSemigroup α) :
    suppVars {w} = w.vars := by simp [suppVars_def]
@[simp, grind =] theorem suppVars_insert {α : Type*} [DecidableEq α] (w : FreeSemigroup α)
    (P : Finset (FreeSemigroup α)) :
    suppVars (insert w P) = w.vars ∪ suppVars P := by simp [suppVars_def]
@[simp, grind =] theorem suppVars_union {α : Type*} [DecidableEq α]
    (P Q : Finset (FreeSemigroup α)) :
    suppVars (P ∪ Q) = suppVars P ∪ suppVars Q := by simp [suppVars_def, Finset.union_biUnion]
theorem suppVars_mono {α : Type*} [DecidableEq α] {P Q : Finset (FreeSemigroup α)}
    (h : P ⊆ Q) : suppVars P ⊆ suppVars Q := fun _ hx ↦
  let ⟨w, hw, hxw⟩ := mem_suppVars_iff.mp hx; mem_suppVars_iff.mpr ⟨w, h hw, hxw⟩
theorem suppVars_nonempty {α : Type*} [DecidableEq α] {P : Finset (FreeSemigroup α)}
    (hP : P.Nonempty) : (suppVars P).Nonempty :=
  let ⟨w, hw⟩ := hP; let ⟨x, hx⟩ := w.vars_nonempty; ⟨x, mem_suppVars_iff.mpr ⟨w, hw, hx⟩⟩
@[simp, grind =] theorem suppVars_wordSupport {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) : suppVars t.wordSupport = t.varFinset := by
  rw [suppVars_def, ← Term.varFinset_eq_biUnion_vars]

/-- Semantic evaluation of a nonempty finite polynomial (set of words) `P` in an
`AddIdempSemiring S` under assignment `v : α → S`. -/
def polyEval {S α : Type*} [AddIdempSemiring S] (P : Finset (FreeSemigroup α))
    (hP : P.Nonempty) (v : α → S) : S :=
  AddIdempSemiring.finsetSum P hP (FreeSemigroup.lift v)
theorem polyEval_def {S α : Type*} [AddIdempSemiring S] (P : Finset (FreeSemigroup α))
    (hP : P.Nonempty) (v : α → S) :
    polyEval P hP v = AddIdempSemiring.finsetSum P hP (FreeSemigroup.lift v) := (rfl)
@[simp, grind =] theorem polyEval_singleton {S α : Type*} [AddIdempSemiring S]
    (w : FreeSemigroup α) (v : α → S) :
    polyEval {w} (Finset.singleton_nonempty w) v = FreeSemigroup.lift v w := by simp [polyEval_def]
theorem polyEval_insert {S α : Type*} [AddIdempSemiring S] [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) (q : FreeSemigroup α) (v : α → S) :
    polyEval (insert q P) (Finset.insert_nonempty q P) v =
      FreeSemigroup.lift v q + polyEval P hP v := by
  rw [polyEval_def, polyEval_def, AddIdempSemiring.finsetSum_insert]
@[simp] theorem polyEval_union {S α : Type*} [AddIdempSemiring S] [DecidableEq α]
    {P Q : Finset (FreeSemigroup α)} (hP : P.Nonempty) (hQ : Q.Nonempty) (v : α → S) :
    polyEval (P ∪ Q) (hP.mono Finset.subset_union_left) v =
      polyEval P hP v + polyEval Q hQ v := by
  rw [polyEval_def, polyEval_def, polyEval_def, AddIdempSemiring.finsetSum_union]
theorem natLE_polyEval_of_mem {S α : Type*} [AddIdempSemiring S]
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) {w : FreeSemigroup α} (hw : w ∈ P)
    (v : α → S) : natLE (FreeSemigroup.lift v w) (polyEval P hP v) :=
  AddIdempSemiring.natLE_finsetSum hP (FreeSemigroup.lift v) hw
theorem polyEval_natLE_iff {S α : Type*} [AddIdempSemiring S]
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) (v : α → S) {b : S} :
    natLE (polyEval P hP v) b ↔ ∀ w ∈ P, natLE (FreeSemigroup.lift v w) b :=
  AddIdempSemiring.finsetSum_natLE_iff hP (FreeSemigroup.lift v)

/-- `FreeSemigroup.lift v w` depends only on the values of `v` on `w.vars`. -/
theorem lift_eq_of_eq_on_vars {S α : Type*} [Semigroup S] [DecidableEq α]
    (w : FreeSemigroup α) {v₁ v₂ : α → S} (hv : ∀ x ∈ w.vars, v₁ x = v₂ x) :
    FreeSemigroup.lift v₁ w = FreeSemigroup.lift v₂ w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp only [FreeSemigroup.lift_of]; exact hv a (by simp)
  | ih2 a y _ ihy =>
    rw [FreeSemigroup.lift_of_mul, FreeSemigroup.lift_of_mul,
      hv a (by simp [FreeSemigroup.vars_mul]),
      ihy (fun x hx ↦ hv x (by simp [FreeSemigroup.vars_mul, hx]))]

/-- `polyEval P hP v` depends only on the restriction of `v` to `suppVars P`. -/
theorem polyEval_eq_of_eq_on_suppVars {S α : Type*} [AddIdempSemiring S] [DecidableEq α]
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) {v₁ v₂ : α → S}
    (hv : ∀ x ∈ suppVars P, v₁ x = v₂ x) : polyEval P hP v₁ = polyEval P hP v₂ :=
  AddIdempSemiring.finsetSum_congr hP hP rfl fun w hw ↦
    lift_eq_of_eq_on_vars w fun x hx ↦ hv x (mem_suppVars_iff.mpr ⟨w, hw, hx⟩)

private lemma mem_wordSupport_termListSum {α : Type*} [DecidableEq α]
    {l : List (addIdempSemiring.Term α)} (hl : l ≠ []) {w : FreeSemigroup α} :
    w ∈ (AddIdempSemiring.termListSum l hl).wordSupport ↔ ∃ t ∈ l, w ∈ t.wordSupport := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons t ts ih =>
    cases ts with
    | nil => simp
    | cons t₂ ts' =>
      rw [AddIdempSemiring.termListSum_cons_cons, Term.wordSupport_addTerm,
        Finset.mem_union, ih (List.cons_ne_nil t₂ ts')]; simp

/-- Noncomputable canonical `addIdempSemiring`-term representing a nonempty finite polynomial
`P : Finset (FreeSemigroup α)` as a sum of its monomials. -/
noncomputable def polyTerm {α : Type*} (P : Finset (FreeSemigroup α))
    (hP : P.Nonempty) : addIdempSemiring.Term α :=
  AddIdempSemiring.termListSum (P.toList.map FreeSemigroup.toTerm)
    (by simpa [Finset.toList_eq_nil] using hP.ne_empty)
theorem polyTerm_def {α : Type*} (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) :
    polyTerm P hP = AddIdempSemiring.termListSum (P.toList.map FreeSemigroup.toTerm)
      (by simpa [Finset.toList_eq_nil] using hP.ne_empty) := (rfl)
@[simp, grind =] theorem wordSupport_polyTerm {α : Type*} [DecidableEq α]
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) : (polyTerm P hP).wordSupport = P := by
  ext w; rw [polyTerm_def, mem_wordSupport_termListSum]; simp
@[simp, grind =] theorem varFinset_polyTerm {α : Type*} [DecidableEq α]
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) :
    (polyTerm P hP).varFinset = suppVars P := by rw [← suppVars_wordSupport, wordSupport_polyTerm]
@[simp, grind =] theorem realize_polyTerm {S α : Type*} [AddIdempSemiring S]
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) (v : α → S) :
    (polyTerm P hP).realize v = polyEval P hP v := by
  classical
  rw [AddIdempSemiring.realize_eq_finsetSum_wordSupport, polyEval_def]
  exact AddIdempSemiring.finsetSum_congr _ hP (wordSupport_polyTerm P hP) fun _ _ ↦ rfl

/-- Noncomputable canonical `aiZeroLang`-term representing a nonempty finite polynomial
`P : Finset (FreeSemigroup α)` without occurrences of `0`. -/
noncomputable def polyZeroTerm {α : Type*} (P : Finset (FreeSemigroup α))
    (hP : P.Nonempty) : aiZeroLang.Term α := liftTerm (polyTerm P hP)
theorem polyZeroTerm_def {α : Type*} (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) :
    polyZeroTerm P hP = liftTerm (polyTerm P hP) := (rfl)
@[simp, grind =] theorem realize_polyZeroTerm {S α : Type*} [AddIdempSemiring S] [Zero S]
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) (v : α → S) :
    (polyZeroTerm P hP).realize v = polyEval P hP v := by
  rw [polyZeroTerm_def, realize_liftTerm, realize_polyTerm]
@[simp, grind =] theorem varFinset_polyZeroTerm {α : Type*} [DecidableEq α]
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) :
    (polyZeroTerm P hP).varFinset = suppVars P := by
  rw [polyZeroTerm_def, liftTerm_varFinset, varFinset_polyTerm]
@[simp] theorem hasZeroSym_polyZeroTerm {α : Type*}
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) : ¬ hasZeroSym (polyZeroTerm P hP) := by
  rw [polyZeroTerm_def]; exact hasZeroSym_liftTerm _

theorem derives_aiZeroAiAxioms_liftTerm_polyZeroTerm {α : Type u} [DecidableEq α]
    (t : addIdempSemiring.Term α) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation)
      (liftTerm t) (polyZeroTerm t.wordSupport t.wordSupport_nonempty) := by
  rw [polyZeroTerm_def]
  exact derives_aiZeroAiAxioms_of_derives_aiAxioms
    (AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq
      (wordSupport_polyTerm t.wordSupport t.wordSupport_nonempty).symm)

/-- Every `0`-free `aiZeroLang`-term is derivably equivalent under `aiZeroAiAxioms` to a
polynomial normal form `polyZeroTerm P hP`. -/
theorem exists_polyZeroTerm_of_not_hasZeroSym {α : Type u}
    {t : aiZeroLang.Term α} (ht : ¬ hasZeroSym t) :
    ∃ (P : Finset (FreeSemigroup α)) (hP : P.Nonempty),
      Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation) t (polyZeroTerm P hP) := by
  classical
  rcases exists_eq_liftTerm_of_not_hasZeroSym ht with ⟨s, rfl⟩
  exact ⟨s.wordSupport, s.wordSupport_nonempty, derives_aiZeroAiAxioms_liftTerm_polyZeroTerm s⟩

/-- A singleton polynomial normal form `polyZeroTerm {w}` is derivably equal to `wordZeroTerm w`. -/
theorem derives_aiZeroAiAxioms_polyZeroTerm_singleton {α : Type u} (w : FreeSemigroup α) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation)
      (polyZeroTerm {w} (Finset.singleton_nonempty w)) (wordZeroTerm w) := by
  classical
  rw [polyZeroTerm_def, wordZeroTerm_def]
  refine derives_aiZeroAiAxioms_of_derives_aiAxioms
    (AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq ?_)
  rw [wordSupport_polyTerm, Term.wordSupport_toTerm]

/-- Inserting a monomial `q` into `P` is derivably equal to adding `wordZeroTerm q` to
`polyZeroTerm P hP`. -/
theorem derives_aiZeroAiAxioms_polyZeroTerm_insert {α : Type u} [DecidableEq α]
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) (q : FreeSemigroup α) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation)
      (polyZeroTerm (insert q P) (Finset.insert_nonempty q P))
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm q)) := by
  rw [polyZeroTerm_def, polyZeroTerm_def, wordZeroTerm_def, ← liftTerm_addTerm]
  refine derives_aiZeroAiAxioms_of_derives_aiAxioms
    (AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq ?_)
  rw [wordSupport_polyTerm, Term.wordSupport_addTerm, wordSupport_polyTerm,
    Term.wordSupport_toTerm, Finset.insert_eq, Finset.union_comm]

/-- Union of two polynomials `P ∪ Q` is derivably equal to `polyZeroTerm P + polyZeroTerm Q`. -/
theorem derives_aiZeroAiAxioms_polyZeroTerm_union {α : Type u} [DecidableEq α]
    (P Q : Finset (FreeSemigroup α)) (hP : P.Nonempty) (hQ : Q.Nonempty) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation)
      (polyZeroTerm (P ∪ Q) (hP.mono Finset.subset_union_left))
      (addTerm₀ (polyZeroTerm P hP) (polyZeroTerm Q hQ)) := by
  rw [polyZeroTerm_def, polyZeroTerm_def, polyZeroTerm_def, ← liftTerm_addTerm]
  refine derives_aiZeroAiAxioms_of_derives_aiAxioms
    (AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq ?_)
  rw [wordSupport_polyTerm, Term.wordSupport_addTerm, wordSupport_polyTerm, wordSupport_polyTerm]

/-- Any monomial `q ∈ P` is absorbed by `polyZeroTerm P hP` modulo `aiZeroAiAxioms`. -/
theorem derives_aiZeroAiAxioms_polyZeroTerm_add_of_mem {α : Type u}
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) {q : FreeSemigroup α} (hq : q ∈ P) :
    Derives (aiZeroAiAxioms : Set aiZeroLang.FinEquation)
      (polyZeroTerm P hP) (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm q)) := by
  classical
  have hterm : polyZeroTerm P hP = polyZeroTerm (insert q P) (Finset.insert_nonempty q P) := by
    congr 1; exact (Finset.insert_eq_of_mem hq).symm
  conv_lhs => rw [hterm]
  exact derives_aiZeroAiAxioms_polyZeroTerm_insert P hP q

theorem derives_polyZeroTerm_insert_of_absorb {α : Type u} [DecidableEq α]
    {E : Set aiZeroLang.FinEquation} (hE : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E)
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) {q : FreeSemigroup α}
    (hq : Derives E (polyZeroTerm P hP) (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm q))) :
    Derives E (polyZeroTerm P hP) (polyZeroTerm (insert q P) (Finset.insert_nonempty q P)) :=
  hq.trans ((derives_aiZeroAiAxioms_polyZeroTerm_insert P hP q).symm.mono hE)

/-- One-sided finite-set absorption: if `E` contains `aiZeroAiAxioms` and absorbs every monomial
`q ∈ Q` into `t` (`t ≈ t + q`), then `E` derives `t ≈ t + polyZeroTerm Q hQ`. -/
theorem derives_addTerm₀_polyZeroTerm_of_forall_absorb {α : Type u}
    {E : Set aiZeroLang.FinEquation} (hE : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E)
    (t : aiZeroLang.Term α) (Q : Finset (FreeSemigroup α)) (hQ : Q.Nonempty)
    (habs : ∀ q ∈ Q, Derives E t (addTerm₀ t (wordZeroTerm q))) :
    Derives E t (addTerm₀ t (polyZeroTerm Q hQ)) := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hQ).elim
  | @insert q S hqS ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact (habs q (Finset.mem_singleton_self q)).trans (derives_addTerm₀ (Derives.refl t)
        ((derives_aiZeroAiAxioms_polyZeroTerm_singleton q).symm.mono hE))
    · have ihS := ih hS (fun x hx ↦ habs x (Finset.mem_insert_of_mem hx))
      have hq := habs q (Finset.mem_insert_self q S)
      exact (ihS.trans (derives_addTerm₀ hq (Derives.refl _))).trans
        (((derives_aiZeroAiAxioms_add_assoc t (wordZeroTerm q) (polyZeroTerm S hS)).mono hE).trans
          ((derives_addTerm₀ (Derives.refl t)
            ((derives_aiZeroAiAxioms_add_comm (wordZeroTerm q) (polyZeroTerm S hS)).mono hE)).trans
            (derives_addTerm₀ (Derives.refl t)
              ((derives_aiZeroAiAxioms_polyZeroTerm_insert S hS q).symm.mono hE))))

theorem derives_polyZeroTerm_union_of_forall_absorb {α : Type u} [DecidableEq α]
    {E : Set aiZeroLang.FinEquation} (hE : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E)
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) (S : Finset (FreeSemigroup α))
    (habs : ∀ q ∈ S,
      Derives E (polyZeroTerm P hP) (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm q))) :
    Derives E (polyZeroTerm P hP) (polyZeroTerm (P ∪ S) (hP.mono Finset.subset_union_left)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have heq : polyZeroTerm (P ∪ ∅) (hP.mono Finset.subset_union_left) = polyZeroTerm P hP := by
      congr 1; exact Finset.union_empty P
    rw [heq]; exact Derives.refl _
  · exact (derives_addTerm₀_polyZeroTerm_of_forall_absorb hE (polyZeroTerm P hP) S hS habs).trans
      ((derives_aiZeroAiAxioms_polyZeroTerm_union P S hP hS).symm.mono hE)

/-- **Mutual single-monomial absorption criterion**: if `E` contains `aiZeroAiAxioms`, `P` absorbs
every monomial `q ∈ Q` (`P ≈ P + q`), and `Q` absorbs every monomial `p ∈ P` (`Q ≈ Q + p`),
then `E` derives `P ≈ Q`. -/
theorem derives_polyZeroTerm_eq_of_forall_absorb {α : Type u}
    {E : Set aiZeroLang.FinEquation} (hE : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E)
    {P Q : Finset (FreeSemigroup α)} (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hPQ : ∀ q ∈ Q,
      Derives E (polyZeroTerm P hP) (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm q)))
    (hQP : ∀ p ∈ P,
      Derives E (polyZeroTerm Q hQ) (addTerm₀ (polyZeroTerm Q hQ) (wordZeroTerm p))) :
    Derives E (polyZeroTerm P hP) (polyZeroTerm Q hQ) :=
  (derives_addTerm₀_polyZeroTerm_of_forall_absorb hE (polyZeroTerm P hP) Q hQ hPQ).trans
    (((derives_aiZeroAiAxioms_add_comm (polyZeroTerm P hP) (polyZeroTerm Q hQ)).mono hE).trans
      (derives_addTerm₀_polyZeroTerm_of_forall_absorb hE (polyZeroTerm Q hQ) P hP hQP).symm)

/-! ### Non-Vacuity Witnesses -/

theorem exists_hasZeroSym_and_not :
    ∃ t₁ t₂ : aiZeroLang.Term (Fin 2), hasZeroSym t₁ ∧ ¬ hasZeroSym t₂ :=
  ⟨addTerm₀ (.var 0) zeroTerm, mulTerm₀ (.var 0) (.var 1), by simp, by simp⟩

end Papers.arxiv_2609_14349
