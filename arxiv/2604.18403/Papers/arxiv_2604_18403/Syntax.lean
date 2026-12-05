module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Eugenio Orlandelli, "Nested
   Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability
   Rules", arXiv:2604.18403 (v1), https://arxiv.org/abs/2604.18403v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Equiv.Defs

/-!
# Quantified Modal Logic Language in Negation Normal Form

Formalization of the core object language $\mathcal{L}$ of `arXiv:2604.18403v1`
(`body-prelims2.tex:4-12`): locally nameless negation-normal-form quantified modal formulas with
equality and rigid constants, together with negation dual `Formula.neg`, syntactic length
`Formula.length`, free-variable substitution `Formula.subst`, binder opening `Formula.openAt`,
binder abstraction `Formula.absAt`, and free variables `Formula.freeVars`.

## Main declarations

- `Papers.arxiv_2604_18403.Term`, `Papers.arxiv_2604_18403.ScopedTerm`,
  `Papers.arxiv_2604_18403.Formula`: free terms, binder-indexed terms, and NNF formulas.
- `Papers.arxiv_2604_18403.Formula.neg`, `Papers.arxiv_2604_18403.Formula.length`,
  `Papers.arxiv_2604_18403.Formula.subst`, `Papers.arxiv_2604_18403.Formula.openAt`,
  `Papers.arxiv_2604_18403.Formula.absAt`, `Papers.arxiv_2604_18403.Formula.freeVars`.

## Source correspondence

- `body-prelims2.tex:4-12`: `Term`, `ScopedTerm`, `Formula`, `Formula.neg`, `Formula.length`,
  `Formula.subst`, `Formula.open0`, `Formula.abs0`, `Formula.freeVars`.

## Formalization Notes

None in syntax.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃

section Types

@[expose] public section

/-- Free terms of the quantified modal language: variables `Var` and rigid constants `Con`. -/
inductive Term (Var : Type u₁) (Con : Type u₂) : Type (max u₁ u₂)
  /-- A free individual variable. -/
  | fvar : Var → Term Var Con
  /-- A constant symbol. -/
  | con : Con → Term Var Con
  deriving DecidableEq

/-- Terms inside `n` enclosing quantifiers: bound indices `Fin n` or free `Term Var Con`. -/
abbrev ScopedTerm (Var : Type u₁) (Con : Type u₂) (n : ℕ) : Type (max u₁ u₂) :=
  Fin n ⊕ Term Var Con

/-- Quantified modal formulas in negation normal form under `n` enclosing quantifiers, over
variables `Var`, constants `Con`, and arity-indexed predicate symbols `Rel`. -/
inductive Formula (Var : Type u₁) (Con : Type u₂) (Rel : ℕ → Type u₃) : ℕ →
    Type (max u₁ u₂ u₃)
  /-- Positive atomic predicate `P(t₁, ..., tₘ)`. -/
  | pred {n m : ℕ} (P : Rel m) (ts : Fin m → ScopedTerm Var Con n) : Formula Var Con Rel n
  /-- Negative atomic predicate `¬P(t₁, ..., tₘ)`. -/
  | npred {n m : ℕ} (P : Rel m) (ts : Fin m → ScopedTerm Var Con n) : Formula Var Con Rel n
  /-- Equality atom `t = s`. -/
  | eq {n : ℕ} (t s : ScopedTerm Var Con n) : Formula Var Con Rel n
  /-- Inequality atom `t ≠ s`. -/
  | neq {n : ℕ} (t s : ScopedTerm Var Con n) : Formula Var Con Rel n
  /-- Disjunction `φ ∨ ψ`. -/
  | or {n : ℕ} (φ ψ : Formula Var Con Rel n) : Formula Var Con Rel n
  /-- Conjunction `φ ∧ ψ`. -/
  | and {n : ℕ} (φ ψ : Formula Var Con Rel n) : Formula Var Con Rel n
  /-- Existential quantification `∃ x φ`. -/
  | ex {n : ℕ} (φ : Formula Var Con Rel (n + 1)) : Formula Var Con Rel n
  /-- Universal quantification `∀ x φ`. -/
  | all {n : ℕ} (φ : Formula Var Con Rel (n + 1)) : Formula Var Con Rel n
  /-- Modal diamond `◇ φ`. -/
  | dia {n : ℕ} (φ : Formula Var Con Rel n) : Formula Var Con Rel n
  /-- Modal box `□ φ`. -/
  | box {n : ℕ} (φ : Formula Var Con Rel n) : Formula Var Con Rel n

end

end Types

section TermAPI

variable {Var : Type u₁} {Con : Type u₂}

public section

/-- Substitute free variable `x` by free term `s` in a free term `t`. -/
noncomputable def Term.subst (t : Term Var Con) (x : Var) (s : Term Var Con) : Term Var Con :=
  match t with
  | .fvar y => by classical exact if y = x then s else .fvar y
  | .con a => .con a

@[simp] theorem Term.subst_fvar_self (x : Var) (s : Term Var Con) :
    (Term.fvar x).subst x s = s := by
  conv_lhs => unfold Term.subst
  simp

@[simp] theorem Term.subst_fvar_of_ne {x y : Var} (h : y ≠ x) (s : Term Var Con) :
    (Term.fvar y).subst x s = .fvar y := by
  conv_lhs => unfold Term.subst
  simp [h]

@[simp] theorem Term.subst_con (x : Var) (s : Term Var Con) (a : Con) :
    (Term.con a : Term Var Con).subst x s = .con a := by
  conv_lhs => unfold Term.subst

/-- Free variable occurring in a `Term`, as a singleton or empty set. -/
def Term.freeVars : Term Var Con → Set Var
  | .fvar y => {y}
  | .con _ => ∅

/-- Definitional expansion of `Term.freeVars`. -/
theorem Term.freeVars_def (t : Term Var Con) :
    t.freeVars = match t with | .fvar y => {y} | .con _ => ∅ := by
  conv_lhs => unfold Term.freeVars
  rfl

@[simp] theorem Term.freeVars_fvar (y : Var) :
    (Term.fvar y : Term Var Con).freeVars = {y} := by
  rw [Term.freeVars_def]

@[simp] theorem Term.freeVars_con (a : Con) :
    (Term.con a : Term Var Con).freeVars = ∅ := by
  rw [Term.freeVars_def]

theorem Term.finite_freeVars (t : Term Var Con) : t.freeVars.Finite := by
  cases t <;> simp

theorem Term.subst_eq_self_of_notMem {x : Var} (s t : Term Var Con) (hx : x ∉ t.freeVars) :
    t.subst x s = t := by
  cases t with
  | fvar y =>
    simp only [freeVars_fvar, Set.mem_singleton_iff] at hx
    exact subst_fvar_of_ne (Ne.symm hx) s
  | con _ => exact subst_con x s _

/-- Embed a free term `t : Term Var Con` into `ScopedTerm Var Con n`. -/
abbrev ScopedTerm.free {n : ℕ} (t : Term Var Con) : ScopedTerm Var Con n := Sum.inr t

/-- A bound variable index `i : Fin n` as a `ScopedTerm Var Con n`. -/
abbrev ScopedTerm.bvar {n : ℕ} (i : Fin n) : ScopedTerm Var Con n := Sum.inl i

/-- Substitute free variable `x` by `s` in a `ScopedTerm`. -/
noncomputable def ScopedTerm.subst {n : ℕ} (x : Var) (s : Term Var Con) :
    ScopedTerm Var Con n → ScopedTerm Var Con n
  | .inl i => .inl i
  | .inr t => .inr (t.subst x s)

@[simp] theorem ScopedTerm.subst_inl {n : ℕ} (x : Var) (s : Term Var Con) (i : Fin n) :
    ScopedTerm.subst x s (.inl i : ScopedTerm Var Con n) = .inl i := by
  conv_lhs => unfold ScopedTerm.subst

@[simp] theorem ScopedTerm.subst_inr {n : ℕ} (x : Var) (s t : Term Var Con) :
    ScopedTerm.subst x s (.inr t : ScopedTerm Var Con n) = .inr (t.subst x s) := by
  conv_lhs => unfold ScopedTerm.subst

/-- Instantiate the bound index `k : Fin (n + 1)` with free term `s : Term Var Con`. -/
def ScopedTerm.openAt {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con) :
    ScopedTerm Var Con (n + 1) → ScopedTerm Var Con n
  | .inl i => k.insertNth (α := fun _ ↦ ScopedTerm Var Con n) (.inr s) (fun j ↦ .inl j) i
  | .inr t => .inr t

/-- Definitional expansion of `ScopedTerm.openAt`. -/
theorem ScopedTerm.openAt_def {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (u : ScopedTerm Var Con (n + 1)) :
    ScopedTerm.openAt k s u = match u with
      | .inl i => k.insertNth (α := fun _ ↦ ScopedTerm Var Con n) (.inr s) (fun j ↦ .inl j) i
      | .inr t => .inr t := by
  conv_lhs => unfold ScopedTerm.openAt
  rfl

@[simp] theorem ScopedTerm.openAt_inr {n : ℕ} (k : Fin (n + 1)) (s t : Term Var Con) :
    ScopedTerm.openAt k s (.inr t : ScopedTerm Var Con (n + 1)) = .inr t := by
  rw [openAt_def]

@[simp] theorem ScopedTerm.openAt_inl_self {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con) :
    ScopedTerm.openAt k s (.inl k : ScopedTerm Var Con (n + 1)) = .inr s := by
  simp [openAt_def]

@[simp] theorem ScopedTerm.openAt_inl_succAbove {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (j : Fin n) :
    ScopedTerm.openAt k s (.inl (k.succAbove j) : ScopedTerm Var Con (n + 1)) = .inl j := by
  simp [openAt_def]

/-- Abstract free variable `x` into bound index `k : Fin (n + 1)`, shifting existing binders. -/
noncomputable def ScopedTerm.absAt {n : ℕ} (k : Fin (n + 1)) (x : Var) :
    ScopedTerm Var Con n → ScopedTerm Var Con (n + 1)
  | .inl i => .inl (k.succAbove i)
  | .inr (.fvar y) => by classical exact if y = x then .inl k else .inr (.fvar y)
  | .inr (.con a) => .inr (.con a)

@[simp] theorem ScopedTerm.absAt_inl {n : ℕ} (k : Fin (n + 1)) (x : Var) (i : Fin n) :
    ScopedTerm.absAt k x (.inl i : ScopedTerm Var Con n) = .inl (k.succAbove i) := by
  conv_lhs => unfold ScopedTerm.absAt

@[simp] theorem ScopedTerm.absAt_inr_con {n : ℕ} (k : Fin (n + 1)) (x : Var) (a : Con) :
    ScopedTerm.absAt k x (.inr (.con a) : ScopedTerm Var Con n) = .inr (.con a) := by
  conv_lhs => unfold ScopedTerm.absAt

@[simp] theorem ScopedTerm.absAt_inr_fvar_self {n : ℕ} (k : Fin (n + 1)) (x : Var) :
    ScopedTerm.absAt k x (.inr (.fvar x) : ScopedTerm Var Con n) = .inl k := by
  conv_lhs => unfold ScopedTerm.absAt
  simp

@[simp] theorem ScopedTerm.absAt_inr_fvar_of_ne {n : ℕ} (k : Fin (n + 1)) {x y : Var}
    (h : y ≠ x) :
    ScopedTerm.absAt k x (.inr (.fvar y) : ScopedTerm Var Con n) = .inr (.fvar y) := by
  conv_lhs => unfold ScopedTerm.absAt
  simp [h]

/-- Free variables occurring in a `ScopedTerm`. -/
def ScopedTerm.freeVars {n : ℕ} : ScopedTerm Var Con n → Set Var
  | .inl _ => ∅
  | .inr t => t.freeVars

@[simp] theorem ScopedTerm.freeVars_inl {n : ℕ} (i : Fin n) :
    ScopedTerm.freeVars (.inl i : ScopedTerm Var Con n) = ∅ := by
  conv_lhs => unfold ScopedTerm.freeVars

@[simp] theorem ScopedTerm.freeVars_inr {n : ℕ} (t : Term Var Con) :
    ScopedTerm.freeVars (.inr t : ScopedTerm Var Con n) = t.freeVars := by
  conv_lhs => unfold ScopedTerm.freeVars

theorem ScopedTerm.finite_freeVars {n : ℕ} (u : ScopedTerm Var Con n) :
    (ScopedTerm.freeVars u).Finite := by
  cases u with
  | inl _ => simp
  | inr t => simp [t.finite_freeVars]

theorem ScopedTerm.subst_openAt {n : ℕ} (k : Fin (n + 1)) (x : Var) (s r : Term Var Con)
    (u : ScopedTerm Var Con (n + 1)) :
    ScopedTerm.subst x r (ScopedTerm.openAt k s u) =
      ScopedTerm.openAt k (s.subst x r) (ScopedTerm.subst x r u) := by
  cases u with
  | inl i =>
    by_cases hik : i = k
    · subst hik; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      simp
  | inr t => simp

theorem ScopedTerm.openAt_absAt {n : ℕ} (k : Fin (n + 1)) (x : Var) (s : Term Var Con)
    (u : ScopedTerm Var Con n) :
    ScopedTerm.openAt k s (ScopedTerm.absAt k x u) = ScopedTerm.subst x s u := by
  cases u with
  | inl i => simp
  | inr t =>
    cases t with
    | fvar y =>
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    | con a => simp

theorem ScopedTerm.openAt_succ_openAt_zero {n : ℕ} (k : Fin (n + 1)) (s t : Term Var Con)
    (u : ScopedTerm Var Con (n + 2)) :
    ScopedTerm.openAt 0 s (ScopedTerm.openAt k.succ t u) =
      ScopedTerm.openAt k t (ScopedTerm.openAt 0 s u) := by
  cases u with
  | inr r => simp
  | inl i =>
    by_cases hik : i = k.succ
    · subst hik
      have h0 : k.succ = (0 : Fin (n + 2)).succAbove k := rfl
      rw [openAt_inl_self, openAt_inr, h0, openAt_inl_succAbove, openAt_inl_self]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      rw [openAt_inl_succAbove]
      refine Fin.cases ?_ ?_ j
      · have h0 : k.succ.succAbove 0 = (0 : Fin (n + 2)) := by
          simp [Fin.succAbove, Fin.lt_def]
        rw [openAt_inl_self, h0, openAt_inl_self, openAt_inr]
      · intro m
        have hm : k.succ.succAbove ((0 : Fin (n + 1)).succAbove m) =
            (0 : Fin (n + 2)).succAbove (k.succAbove m) := by
          rw [show (0 : Fin (n + 1)).succAbove m = m.succ from rfl]
          simp only [Fin.succAbove]
          split_ifs with h₁ h₂ <;> simp_all [Fin.lt_def]; omega
        rw [← show (0 : Fin (n + 1)).succAbove m = m.succ from rfl, openAt_inl_succAbove, hm,
          openAt_inl_succAbove, openAt_inl_succAbove]

theorem ScopedTerm.subst_eq_self_of_notMem {n : ℕ} {x : Var} (s : Term Var Con)
    (u : ScopedTerm Var Con n) (hx : x ∉ ScopedTerm.freeVars u) :
    ScopedTerm.subst x s u = u := by
  cases u with
  | inl i => exact subst_inl x s i
  | inr t =>
    rw [subst_inr, Term.subst_eq_self_of_notMem s t (by simpa using hx)]

theorem ScopedTerm.freeVars_openAt_subset {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (u : ScopedTerm Var Con (n + 1)) :
    ScopedTerm.freeVars (ScopedTerm.openAt k s u) ⊆
      ScopedTerm.freeVars u ∪ s.freeVars := by
  cases u with
  | inl i =>
    by_cases hik : i = k
    · subst hik; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      simp
  | inr t => simp

theorem ScopedTerm.freeVars_absAt {n : ℕ} (k : Fin (n + 1)) (x : Var)
    (u : ScopedTerm Var Con n) :
    ScopedTerm.freeVars (ScopedTerm.absAt k x u) = ScopedTerm.freeVars u \ {x} := by
  cases u with
  | inl i => simp
  | inr t =>
    cases t with
    | fvar y =>
      by_cases hy : y = x
      · subst hy; simp
      · simp only [absAt_inr_fvar_of_ne k hy, freeVars_inr, Term.freeVars_fvar]
        exact (Set.sdiff_singleton_eq_self (by simp [Ne.symm hy])).symm
    | con a => simp

end

end TermAPI

section FormulaCore

variable {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Negation-normal-form dual `¬̇φ` (`Formula.neg`). -/
def Formula.neg : {n : ℕ} → Formula Var Con Rel n → Formula Var Con Rel n
  | _, .pred P ts => .npred P ts
  | _, .npred P ts => .pred P ts
  | _, .eq t s => .neq t s
  | _, .neq t s => .eq t s
  | _, .or φ ψ => .and φ.neg ψ.neg
  | _, .and φ ψ => .or φ.neg ψ.neg
  | _, .ex φ => .all φ.neg
  | _, .all φ => .ex φ.neg
  | _, .dia φ => .box φ.neg
  | _, .box φ => .dia φ.neg

@[simp] theorem Formula.neg_pred {n m : ℕ} (P : Rel m) (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.pred P ts).neg = .npred P ts := by conv_lhs => unfold Formula.neg
@[simp] theorem Formula.neg_npred {n m : ℕ} (P : Rel m) (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.npred P ts).neg = .pred P ts := by conv_lhs => unfold Formula.neg
@[simp] theorem Formula.neg_eq {n : ℕ} (t s : ScopedTerm Var Con n) :
    (Formula.eq t s : Formula Var Con Rel n).neg = .neq t s := by conv_lhs => unfold Formula.neg
@[simp] theorem Formula.neg_neq {n : ℕ} (t s : ScopedTerm Var Con n) :
    (Formula.neq t s : Formula Var Con Rel n).neg = .eq t s := by conv_lhs => unfold Formula.neg
@[simp] theorem Formula.neg_or {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    (φ.or ψ).neg = φ.neg.and ψ.neg := by conv_lhs => unfold Formula.neg
@[simp] theorem Formula.neg_and {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    (φ.and ψ).neg = φ.neg.or ψ.neg := by conv_lhs => unfold Formula.neg
@[simp] theorem Formula.neg_ex {n : ℕ} (φ : Formula Var Con Rel (n + 1)) :
    φ.ex.neg = φ.neg.all := by conv_lhs => unfold Formula.neg
@[simp] theorem Formula.neg_all {n : ℕ} (φ : Formula Var Con Rel (n + 1)) :
    φ.all.neg = φ.neg.ex := by conv_lhs => unfold Formula.neg
@[simp] theorem Formula.neg_dia {n : ℕ} (φ : Formula Var Con Rel n) :
    φ.dia.neg = φ.neg.box := by conv_lhs => unfold Formula.neg
@[simp] theorem Formula.neg_box {n : ℕ} (φ : Formula Var Con Rel n) :
    φ.box.neg = φ.neg.dia := by conv_lhs => unfold Formula.neg

@[simp] theorem Formula.neg_neg : {n : ℕ} → (φ : Formula Var Con Rel n) → φ.neg.neg = φ
  | _, .pred _ _ | _, .npred _ _ | _, .eq _ _ | _, .neq _ _ => by simp
  | _, .or φ ψ | _, .and φ ψ => by simp [Formula.neg_neg φ, Formula.neg_neg ψ]
  | _, .ex φ | _, .all φ | _, .dia φ | _, .box φ => by simp [Formula.neg_neg φ]

/-- Length (connective/quantifier/modal complexity) of a formula, invariant under instantiation
and term substitution. -/
def Formula.length : {n : ℕ} → Formula Var Con Rel n → ℕ
  | _, .pred _ _ | _, .npred _ _ | _, .eq _ _ | _, .neq _ _ => 1
  | _, .or φ ψ | _, .and φ ψ => 1 + φ.length + ψ.length
  | _, .ex φ | _, .all φ | _, .dia φ | _, .box φ => 1 + φ.length

@[simp] theorem Formula.length_pred {n m : ℕ} (P : Rel m) (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.pred P ts).length = 1 := by conv_lhs => unfold Formula.length
@[simp] theorem Formula.length_npred {n m : ℕ} (P : Rel m) (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.npred P ts).length = 1 := by conv_lhs => unfold Formula.length
@[simp] theorem Formula.length_eq {n : ℕ} (t s : ScopedTerm Var Con n) :
    (Formula.eq t s : Formula Var Con Rel n).length = 1 := by conv_lhs => unfold Formula.length
@[simp] theorem Formula.length_neq {n : ℕ} (t s : ScopedTerm Var Con n) :
    (Formula.neq t s : Formula Var Con Rel n).length = 1 := by conv_lhs => unfold Formula.length
@[simp] theorem Formula.length_or {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    (φ.or ψ).length = 1 + φ.length + ψ.length := by conv_lhs => unfold Formula.length
@[simp] theorem Formula.length_and {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    (φ.and ψ).length = 1 + φ.length + ψ.length := by conv_lhs => unfold Formula.length
@[simp] theorem Formula.length_ex {n : ℕ} (φ : Formula Var Con Rel (n + 1)) :
    φ.ex.length = 1 + φ.length := by conv_lhs => unfold Formula.length
@[simp] theorem Formula.length_all {n : ℕ} (φ : Formula Var Con Rel (n + 1)) :
    φ.all.length = 1 + φ.length := by conv_lhs => unfold Formula.length
@[simp] theorem Formula.length_dia {n : ℕ} (φ : Formula Var Con Rel n) :
    φ.dia.length = 1 + φ.length := by conv_lhs => unfold Formula.length
@[simp] theorem Formula.length_box {n : ℕ} (φ : Formula Var Con Rel n) :
    φ.box.length = 1 + φ.length := by conv_lhs => unfold Formula.length

@[simp] theorem Formula.length_neg : {n : ℕ} → (φ : Formula Var Con Rel n) →
    φ.neg.length = φ.length
  | _, .pred _ _ | _, .npred _ _ | _, .eq _ _ | _, .neq _ _ => by simp
  | _, .or φ ψ | _, .and φ ψ => by simp [Formula.length_neg φ, Formula.length_neg ψ]
  | _, .ex φ | _, .all φ | _, .dia φ | _, .box φ => by simp [Formula.length_neg φ]

theorem Formula.length_pos : {n : ℕ} → (φ : Formula Var Con Rel n) → 0 < φ.length
  | _, .pred _ _ | _, .npred _ _ | _, .eq _ _ | _, .neq _ _ => by simp
  | _, .or _ _ | _, .and _ _ | _, .ex _ | _, .all _ | _, .dia _ | _, .box _ => by simp; omega

/-- Capture-avoiding substitution `φ(s/x)` of free term `s` for free variable `x`. -/
noncomputable def Formula.subst (x : Var) (s : Term Var Con) :
    {n : ℕ} → Formula Var Con Rel n → Formula Var Con Rel n
  | _, .pred P ts => .pred P (fun i ↦ ScopedTerm.subst x s (ts i))
  | _, .npred P ts => .npred P (fun i ↦ ScopedTerm.subst x s (ts i))
  | _, .eq t₁ t₂ => .eq (ScopedTerm.subst x s t₁) (ScopedTerm.subst x s t₂)
  | _, .neq t₁ t₂ => .neq (ScopedTerm.subst x s t₁) (ScopedTerm.subst x s t₂)
  | _, .or φ ψ => .or (φ.subst x s) (ψ.subst x s)
  | _, .and φ ψ => .and (φ.subst x s) (ψ.subst x s)
  | _, .ex φ => .ex (φ.subst x s)
  | _, .all φ => .all (φ.subst x s)
  | _, .dia φ => .dia (φ.subst x s)
  | _, .box φ => .box (φ.subst x s)

@[simp] theorem Formula.subst_pred {n m : ℕ} (x : Var) (s : Term Var Con) (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.pred P ts).subst x s = .pred P (fun i ↦ ScopedTerm.subst x s (ts i)) := by
  conv_lhs => unfold Formula.subst
@[simp] theorem Formula.subst_npred {n m : ℕ} (x : Var) (s : Term Var Con) (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.npred P ts).subst x s = .npred P (fun i ↦ ScopedTerm.subst x s (ts i)) := by
  conv_lhs => unfold Formula.subst
@[simp] theorem Formula.subst_eq {n : ℕ} (x : Var) (s : Term Var Con)
    (t₁ t₂ : ScopedTerm Var Con n) :
    (Formula.eq t₁ t₂ : Formula Var Con Rel n).subst x s =
      .eq (ScopedTerm.subst x s t₁) (ScopedTerm.subst x s t₂) := by conv_lhs => unfold Formula.subst
@[simp] theorem Formula.subst_neq {n : ℕ} (x : Var) (s : Term Var Con)
    (t₁ t₂ : ScopedTerm Var Con n) :
    (Formula.neq t₁ t₂ : Formula Var Con Rel n).subst x s =
      .neq (ScopedTerm.subst x s t₁) (ScopedTerm.subst x s t₂) := by
  conv_lhs => unfold Formula.subst
@[simp] theorem Formula.subst_or {n : ℕ} (x : Var) (s : Term Var Con)
    (φ ψ : Formula Var Con Rel n) :
    (φ.or ψ).subst x s = (φ.subst x s).or (ψ.subst x s) := by conv_lhs => unfold Formula.subst
@[simp] theorem Formula.subst_and {n : ℕ} (x : Var) (s : Term Var Con)
    (φ ψ : Formula Var Con Rel n) :
    (φ.and ψ).subst x s = (φ.subst x s).and (ψ.subst x s) := by conv_lhs => unfold Formula.subst
@[simp] theorem Formula.subst_ex {n : ℕ} (x : Var) (s : Term Var Con)
    (φ : Formula Var Con Rel (n + 1)) :
    φ.ex.subst x s = (φ.subst x s).ex := by conv_lhs => unfold Formula.subst
@[simp] theorem Formula.subst_all {n : ℕ} (x : Var) (s : Term Var Con)
    (φ : Formula Var Con Rel (n + 1)) :
    φ.all.subst x s = (φ.subst x s).all := by conv_lhs => unfold Formula.subst
@[simp] theorem Formula.subst_dia {n : ℕ} (x : Var) (s : Term Var Con)
    (φ : Formula Var Con Rel n) :
    φ.dia.subst x s = (φ.subst x s).dia := by conv_lhs => unfold Formula.subst
@[simp] theorem Formula.subst_box {n : ℕ} (x : Var) (s : Term Var Con)
    (φ : Formula Var Con Rel n) :
    φ.box.subst x s = (φ.subst x s).box := by conv_lhs => unfold Formula.subst

@[simp] theorem Formula.neg_subst (x : Var) (s : Term Var Con) :
    {n : ℕ} → (φ : Formula Var Con Rel n) → (φ.subst x s).neg = φ.neg.subst x s
  | _, .pred _ _ | _, .npred _ _ | _, .eq _ _ | _, .neq _ _ => by simp
  | _, .or φ ψ | _, .and φ ψ => by simp [Formula.neg_subst x s φ, Formula.neg_subst x s ψ]
  | _, .ex φ | _, .all φ | _, .dia φ | _, .box φ => by simp [Formula.neg_subst x s φ]

@[simp] theorem Formula.length_subst (x : Var) (s : Term Var Con) :
    {n : ℕ} → (φ : Formula Var Con Rel n) → (φ.subst x s).length = φ.length
  | _, .pred _ _ | _, .npred _ _ | _, .eq _ _ | _, .neq _ _ => by simp
  | _, .or φ ψ | _, .and φ ψ => by simp [Formula.length_subst x s φ, Formula.length_subst x s ψ]
  | _, .ex φ | _, .all φ | _, .dia φ | _, .box φ => by simp [Formula.length_subst x s φ]

/-- Open binder `k : Fin (n + 1)` with free term `s : Term Var Con`. -/
def Formula.openAt : {n : ℕ} → Fin (n + 1) → Term Var Con →
    Formula Var Con Rel (n + 1) → Formula Var Con Rel n
  | _, k, s, .pred P ts => .pred P (fun i ↦ ScopedTerm.openAt k s (ts i))
  | _, k, s, .npred P ts => .npred P (fun i ↦ ScopedTerm.openAt k s (ts i))
  | _, k, s, .eq t₁ t₂ => .eq (ScopedTerm.openAt k s t₁) (ScopedTerm.openAt k s t₂)
  | _, k, s, .neq t₁ t₂ => .neq (ScopedTerm.openAt k s t₁) (ScopedTerm.openAt k s t₂)
  | _, k, s, .or φ ψ => .or (φ.openAt k s) (ψ.openAt k s)
  | _, k, s, .and φ ψ => .and (φ.openAt k s) (ψ.openAt k s)
  | _, k, s, .ex φ => .ex (φ.openAt k.succ s)
  | _, k, s, .all φ => .all (φ.openAt k.succ s)
  | _, k, s, .dia φ => .dia (φ.openAt k s)
  | _, k, s, .box φ => .box (φ.openAt k s)

/-- Open the outermost binder (`0 : Fin (n + 1)`) with free term `s`. -/
abbrev Formula.open0 {n : ℕ} (s : Term Var Con) (φ : Formula Var Con Rel (n + 1)) :
    Formula Var Con Rel n :=
  φ.openAt 0 s

@[simp] theorem Formula.openAt_pred {n m : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (P : Rel m) (ts : Fin m → ScopedTerm Var Con (n + 1)) :
    (Formula.pred P ts).openAt k s = .pred P (fun i ↦ ScopedTerm.openAt k s (ts i)) := by
  conv_lhs => unfold Formula.openAt
@[simp] theorem Formula.openAt_npred {n m : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (P : Rel m) (ts : Fin m → ScopedTerm Var Con (n + 1)) :
    (Formula.npred P ts).openAt k s = .npred P (fun i ↦ ScopedTerm.openAt k s (ts i)) := by
  conv_lhs => unfold Formula.openAt
@[simp] theorem Formula.openAt_eq {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (t₁ t₂ : ScopedTerm Var Con (n + 1)) :
    (Formula.eq t₁ t₂ : Formula Var Con Rel (n + 1)).openAt k s =
      .eq (ScopedTerm.openAt k s t₁) (ScopedTerm.openAt k s t₂) := by
  conv_lhs => unfold Formula.openAt
@[simp] theorem Formula.openAt_neq {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (t₁ t₂ : ScopedTerm Var Con (n + 1)) :
    (Formula.neq t₁ t₂ : Formula Var Con Rel (n + 1)).openAt k s =
      .neq (ScopedTerm.openAt k s t₁) (ScopedTerm.openAt k s t₂) := by
  conv_lhs => unfold Formula.openAt
@[simp] theorem Formula.openAt_or {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (φ ψ : Formula Var Con Rel (n + 1)) :
    (φ.or ψ).openAt k s = (φ.openAt k s).or (ψ.openAt k s) := by conv_lhs => unfold Formula.openAt
@[simp] theorem Formula.openAt_and {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (φ ψ : Formula Var Con Rel (n + 1)) :
    (φ.and ψ).openAt k s = (φ.openAt k s).and (ψ.openAt k s) := by conv_lhs => unfold Formula.openAt
@[simp] theorem Formula.openAt_ex {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (φ : Formula Var Con Rel (n + 2)) :
    φ.ex.openAt k s = (φ.openAt k.succ s).ex := by conv_lhs => unfold Formula.openAt
@[simp] theorem Formula.openAt_all {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (φ : Formula Var Con Rel (n + 2)) :
    φ.all.openAt k s = (φ.openAt k.succ s).all := by conv_lhs => unfold Formula.openAt
@[simp] theorem Formula.openAt_dia {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (φ : Formula Var Con Rel (n + 1)) :
    φ.dia.openAt k s = (φ.openAt k s).dia := by conv_lhs => unfold Formula.openAt
@[simp] theorem Formula.openAt_box {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (φ : Formula Var Con Rel (n + 1)) :
    φ.box.openAt k s = (φ.openAt k s).box := by conv_lhs => unfold Formula.openAt

@[simp] theorem Formula.neg_openAt : {n : ℕ} → (k : Fin (n + 1)) → (s : Term Var Con) →
    (φ : Formula Var Con Rel (n + 1)) → (φ.openAt k s).neg = φ.neg.openAt k s
  | _, _, _, .pred _ _ | _, _, _, .npred _ _ | _, _, _, .eq _ _ | _, _, _, .neq _ _ => by simp
  | _, k, s, .or φ ψ | _, k, s, .and φ ψ => by
    simp [Formula.neg_openAt k s φ, Formula.neg_openAt k s ψ]
  | _, k, s, .ex φ | _, k, s, .all φ => by simp [Formula.neg_openAt k.succ s φ]
  | _, k, s, .dia φ | _, k, s, .box φ => by simp [Formula.neg_openAt k s φ]

@[simp] theorem Formula.length_openAt : {n : ℕ} → (k : Fin (n + 1)) → (s : Term Var Con) →
    (φ : Formula Var Con Rel (n + 1)) → (φ.openAt k s).length = φ.length
  | _, _, _, .pred _ _ | _, _, _, .npred _ _ | _, _, _, .eq _ _ | _, _, _, .neq _ _ => by simp
  | _, k, s, .or φ ψ | _, k, s, .and φ ψ => by
    simp [Formula.length_openAt k s φ, Formula.length_openAt k s ψ]
  | _, k, s, .ex φ | _, k, s, .all φ => by simp [Formula.length_openAt k.succ s φ]
  | _, k, s, .dia φ | _, k, s, .box φ => by simp [Formula.length_openAt k s φ]

/-- Abstract free variable `x` into bound index `k : Fin (n + 1)`. -/
noncomputable def Formula.absAt : {n : ℕ} → Fin (n + 1) → Var →
    Formula Var Con Rel n → Formula Var Con Rel (n + 1)
  | _, k, x, .pred P ts => .pred P (fun i ↦ ScopedTerm.absAt k x (ts i))
  | _, k, x, .npred P ts => .npred P (fun i ↦ ScopedTerm.absAt k x (ts i))
  | _, k, x, .eq t₁ t₂ => .eq (ScopedTerm.absAt k x t₁) (ScopedTerm.absAt k x t₂)
  | _, k, x, .neq t₁ t₂ => .neq (ScopedTerm.absAt k x t₁) (ScopedTerm.absAt k x t₂)
  | _, k, x, .or φ ψ => .or (φ.absAt k x) (ψ.absAt k x)
  | _, k, x, .and φ ψ => .and (φ.absAt k x) (ψ.absAt k x)
  | _, k, x, .ex φ => .ex (φ.absAt k.succ x)
  | _, k, x, .all φ => .all (φ.absAt k.succ x)
  | _, k, x, .dia φ => .dia (φ.absAt k x)
  | _, k, x, .box φ => .box (φ.absAt k x)

/-- Abstract free variable `x` into outermost binder `0`. -/
noncomputable abbrev Formula.abs0 {n : ℕ} (x : Var) (φ : Formula Var Con Rel n) :
    Formula Var Con Rel (n + 1) :=
  φ.absAt 0 x

@[simp] theorem Formula.absAt_pred {n m : ℕ} (k : Fin (n + 1)) (x : Var) (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.pred P ts).absAt k x = .pred P (fun i ↦ ScopedTerm.absAt k x (ts i)) := by
  conv_lhs => unfold Formula.absAt
@[simp] theorem Formula.absAt_npred {n m : ℕ} (k : Fin (n + 1)) (x : Var) (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.npred P ts).absAt k x = .npred P (fun i ↦ ScopedTerm.absAt k x (ts i)) := by
  conv_lhs => unfold Formula.absAt
@[simp] theorem Formula.absAt_eq {n : ℕ} (k : Fin (n + 1)) (x : Var)
    (t₁ t₂ : ScopedTerm Var Con n) :
    (Formula.eq t₁ t₂ : Formula Var Con Rel n).absAt k x =
      .eq (ScopedTerm.absAt k x t₁) (ScopedTerm.absAt k x t₂) := by conv_lhs => unfold Formula.absAt
@[simp] theorem Formula.absAt_neq {n : ℕ} (k : Fin (n + 1)) (x : Var)
    (t₁ t₂ : ScopedTerm Var Con n) :
    (Formula.neq t₁ t₂ : Formula Var Con Rel n).absAt k x =
      .neq (ScopedTerm.absAt k x t₁) (ScopedTerm.absAt k x t₂) := by
  conv_lhs => unfold Formula.absAt
@[simp] theorem Formula.absAt_or {n : ℕ} (k : Fin (n + 1)) (x : Var)
    (φ ψ : Formula Var Con Rel n) :
    (φ.or ψ).absAt k x = (φ.absAt k x).or (ψ.absAt k x) := by conv_lhs => unfold Formula.absAt
@[simp] theorem Formula.absAt_and {n : ℕ} (k : Fin (n + 1)) (x : Var)
    (φ ψ : Formula Var Con Rel n) :
    (φ.and ψ).absAt k x = (φ.absAt k x).and (ψ.absAt k x) := by conv_lhs => unfold Formula.absAt
@[simp] theorem Formula.absAt_ex {n : ℕ} (k : Fin (n + 1)) (x : Var)
    (φ : Formula Var Con Rel (n + 1)) :
    φ.ex.absAt k x = (φ.absAt k.succ x).ex := by conv_lhs => unfold Formula.absAt
@[simp] theorem Formula.absAt_all {n : ℕ} (k : Fin (n + 1)) (x : Var)
    (φ : Formula Var Con Rel (n + 1)) :
    φ.all.absAt k x = (φ.absAt k.succ x).all := by conv_lhs => unfold Formula.absAt
@[simp] theorem Formula.absAt_dia {n : ℕ} (k : Fin (n + 1)) (x : Var)
    (φ : Formula Var Con Rel n) :
    φ.dia.absAt k x = (φ.absAt k x).dia := by conv_lhs => unfold Formula.absAt
@[simp] theorem Formula.absAt_box {n : ℕ} (k : Fin (n + 1)) (x : Var)
    (φ : Formula Var Con Rel n) :
    φ.box.absAt k x = (φ.absAt k x).box := by conv_lhs => unfold Formula.absAt

/-- Free variables occurring in a formula. -/
def Formula.freeVars : {n : ℕ} → Formula Var Con Rel n → Set Var
  | _, .pred _ ts | _, .npred _ ts => ⋃ i, ScopedTerm.freeVars (ts i)
  | _, .eq t₁ t₂ | _, .neq t₁ t₂ => ScopedTerm.freeVars t₁ ∪ ScopedTerm.freeVars t₂
  | _, .or φ ψ | _, .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | _, .ex φ | _, .all φ | _, .dia φ | _, .box φ => φ.freeVars

@[simp] theorem Formula.freeVars_pred {n m : ℕ} (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.pred P ts).freeVars = ⋃ i, ScopedTerm.freeVars (ts i) := by
  conv_lhs => unfold Formula.freeVars
@[simp] theorem Formula.freeVars_npred {n m : ℕ} (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.npred P ts).freeVars = ⋃ i, ScopedTerm.freeVars (ts i) := by
  conv_lhs => unfold Formula.freeVars
@[simp] theorem Formula.freeVars_eq {n : ℕ} (t₁ t₂ : ScopedTerm Var Con n) :
    (Formula.eq t₁ t₂ : Formula Var Con Rel n).freeVars =
      ScopedTerm.freeVars t₁ ∪ ScopedTerm.freeVars t₂ := by
  conv_lhs => unfold Formula.freeVars
@[simp] theorem Formula.freeVars_neq {n : ℕ} (t₁ t₂ : ScopedTerm Var Con n) :
    (Formula.neq t₁ t₂ : Formula Var Con Rel n).freeVars =
      ScopedTerm.freeVars t₁ ∪ ScopedTerm.freeVars t₂ := by
  conv_lhs => unfold Formula.freeVars
@[simp] theorem Formula.freeVars_or {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    (φ.or ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by conv_lhs => unfold Formula.freeVars
@[simp] theorem Formula.freeVars_and {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    (φ.and ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by conv_lhs => unfold Formula.freeVars
@[simp] theorem Formula.freeVars_ex {n : ℕ} (φ : Formula Var Con Rel (n + 1)) :
    φ.ex.freeVars = φ.freeVars := by conv_lhs => unfold Formula.freeVars
@[simp] theorem Formula.freeVars_all {n : ℕ} (φ : Formula Var Con Rel (n + 1)) :
    φ.all.freeVars = φ.freeVars := by conv_lhs => unfold Formula.freeVars
@[simp] theorem Formula.freeVars_dia {n : ℕ} (φ : Formula Var Con Rel n) :
    φ.dia.freeVars = φ.freeVars := by conv_lhs => unfold Formula.freeVars
@[simp] theorem Formula.freeVars_box {n : ℕ} (φ : Formula Var Con Rel n) :
    φ.box.freeVars = φ.freeVars := by conv_lhs => unfold Formula.freeVars

end

end FormulaCore

end Papers.arxiv_2604_18403
