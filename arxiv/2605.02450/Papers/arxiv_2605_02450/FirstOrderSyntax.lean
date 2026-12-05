module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Carlos Pereira, Victor
   Barroso-Nascimento, Elaine Pimentel, "Glivenko's theorems from an ecumenical perspective",
   arXiv:2605.02450 (v1), https://arxiv.org/abs/2605.02450v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Syntax

/-!
# First-Order Intuitionistic, Classical, and Prawitz Ecumenical Syntax

Locally nameless first-order syntax over an arbitrary `FirstOrder.Language` `L` and free-variable
type `α`, supporting classical/intuitionistic first-order formulas (`NIFormula`), Prawitz's
ecumenical first-order formulas (`NEFormula`) with neutral conjunction, falsum, and universal
quantification alongside intuitionistic/classical modes for atomic predicates, disjunction,
implication, and existential quantification, bound-variable substitution and lifting infrastructure,
Kuroda's negative translation on `NIFormula`, and the canonical intuitionistic embedding
`NIFormula.toNE`.

## Main declarations

- `Papers.arxiv_2605_02450.Mode`: intuitionistic (`int`) vs. classical (`class`) operator mode.
- `Papers.arxiv_2605_02450.liftSubst`: lifts a bound-variable substitution under one binder.
- `Papers.arxiv_2605_02450.NIFormula`: first-order intuitionistic/classical formulas with
  `neg`, `top`, `iff`, `IsAllFree`, `substBound`, `weakenLast`, `substLast`, `liftLast`,
  `relabelFree`, `kurodaInner`, `kuroda`, and `toNE`.
- `Papers.arxiv_2605_02450.NEFormula`: Prawitz ecumenical first-order formulas with `neg`,
  `IsClassicalMainOp`, `replaceMainClassicalOp`, `substBound`, `weakenLast`, `substLast`,
  `liftLast`, and `relabelFree`.

## Source correspondence

- `arXiv:2605.02450v1` Section 1: standard first-order intuitionistic/classical language,
  $\forall$-free fragment (`NIFormula.IsAllFree`), and Kuroda's translation (`NIFormula.kuroda`).
- `arXiv:2605.02450v1` Section 2: Prawitz's ecumenical first-order language for $\mathsf{NE}$
  (`NEFormula`, `Mode`) and replacement of a classical main operator by its intuitionistic
  counterpart (`NEFormula.IsClassicalMainOp`, `NEFormula.replaceMainClassicalOp`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02450

open FirstOrder Language

universe u v w w'

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}

/-- Polarity mode distinguishing intuitionistic and classical ecumenical operators. -/
inductive Mode : Type
  | int
  | class
  deriving DecidableEq, Inhabited

section SubstHelpers

private theorem term_subst_var (t : L.Term α) : t.subst Term.var = t := by
  induction t with | var => rfl | func _ _ ih => simp [ih]

private theorem term_subst_var_sum {n : ℕ} (t : L.Term (α ⊕ Fin n)) :
    t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i ↦ &i) = t := by
  induction t with | var x => cases x <;> rfl | func _ _ ih => simp only [Term.subst, ih]

private theorem term_subst_subst {γ : Type*} (t : L.Term α)
    (f : α → L.Term β) (g : β → L.Term γ) :
    (t.subst f).subst g = t.subst (fun a ↦ (f a).subst g) := by
  induction t with | var => rfl | func _ _ ih => simp [ih]

private theorem term_relabel_subst {γ : Type*} (t : L.Term α) (f : α → L.Term β) (g : β → γ) :
    (t.subst f).relabel g = t.subst (fun a ↦ (f a).relabel g) := by
  induction t with | var => rfl | func _ _ ih => simp [ih]

private theorem term_subst_relabel {γ : Type*} (t : L.Term α) (f : α → β) (g : β → L.Term γ) :
    (t.relabel f).subst g = t.subst (g ∘ f) := by
  induction t with | var => rfl | func _ _ ih => simp [ih]

private theorem term_subst_castSucc {n : ℕ} (t : L.Term (α ⊕ Fin n)) :
    t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i ↦ Term.var (Sum.inr i.castSucc)) =
      t.relabel (Sum.map id Fin.castSucc) := by
  induction t with
  | var x => cases x <;> rfl
  | func _ _ ih => simp only [Term.subst, Term.relabel, ih]

private theorem term_subst_snoc_castSucc {m : ℕ} (u t : L.Term (α ⊕ Fin m)) :
    (u.relabel (Sum.map id Fin.castSucc)).subst
        (Sum.elim (Term.var ∘ Sum.inl) (Fin.snoc (fun j ↦ &j) t)) = u := by
  rw [term_subst_relabel]
  rw [show Sum.elim (Term.var ∘ Sum.inl) (Fin.snoc (fun j ↦ &j) t) ∘ Sum.map id Fin.castSucc =
    (Term.var : α ⊕ Fin m → L.Term (α ⊕ Fin m)) from funext fun x ↦ by cases x <;> simp]
  exact term_subst_var u

/-- Lifts a bound-variable substitution `σ : Fin n → L.Term (α ⊕ Fin m)` under one binder. -/
def liftSubst {L : Language.{u, v}} {α : Type w} {n m : ℕ}
    (σ : Fin n → L.Term (α ⊕ Fin m)) : Fin (n + 1) → L.Term (α ⊕ Fin (m + 1)) :=
  Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last m))

/-- Definitional unfolding lemma for `liftSubst`. -/
theorem liftSubst_def {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)) :
    liftSubst σ = Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last m)) :=
  rfl

/-- Applying a lifted substitution to a shifted index `i.castSucc` relabels `σ i`. -/
@[simp] theorem liftSubst_castSucc {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)) (i : Fin n) :
    liftSubst σ i.castSucc = (σ i).relabel (Sum.map id Fin.castSucc) :=
  Fin.snoc_castSucc ..

/-- Applying a lifted substitution to the newly bound index `Fin.last n` gives `&(Fin.last m)`. -/
@[simp] theorem liftSubst_last {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)) :
    liftSubst σ (Fin.last n) = &(Fin.last m) :=
  Fin.snoc_last ..

private theorem liftSubst_var {n : ℕ} :
    liftSubst (fun i : Fin n ↦ (&i : L.Term (α ⊕ Fin n))) = fun j ↦ &j := by
  funext j; cases j using Fin.lastCases <;> simp [Function.comp_apply]

private theorem liftSubst_subst_comp {n m k : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (τ : Fin m → L.Term (α ⊕ Fin k)) :
    liftSubst (fun i ↦ (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) =
      fun j ↦ (liftSubst σ j).subst (Sum.elim (Term.var ∘ Sum.inl) (liftSubst τ)) := by
  funext j
  cases j using Fin.lastCases with
  | cast i =>
    simp only [liftSubst_castSucc, term_relabel_subst, term_subst_relabel]
    congr 1; funext x; cases x with | inl a => rfl | inr r => simp
  | last => simp

end SubstHelpers

/-- First-order intuitionistic/classical formulas with free variables in `α` and `n` bound
variables indexed by `Fin n` (outermost binder at `Fin.last n`). -/
inductive NIFormula (L : Language.{u, v}) (α : Type w) : ℕ → Type (max u v w)
  | atom {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) : NIFormula L α n
  | bot {n : ℕ} : NIFormula L α n
  | and {n : ℕ} (φ ψ : NIFormula L α n) : NIFormula L α n
  | or {n : ℕ} (φ ψ : NIFormula L α n) : NIFormula L α n
  | imp {n : ℕ} (φ ψ : NIFormula L α n) : NIFormula L α n
  | all {n : ℕ} (φ : NIFormula L α (n + 1)) : NIFormula L α n
  | ex {n : ℕ} (φ : NIFormula L α (n + 1)) : NIFormula L α n

namespace NIFormula

instance {n : ℕ} : Inhabited (NIFormula L α n) := ⟨.bot⟩

/-- Negation `¬φ`, defined as `φ → ⊥`. -/
def neg {n : ℕ} (φ : NIFormula L α n) : NIFormula L α n := φ.imp .bot

/-- Definitional unfolding lemma for `NIFormula.neg`. -/
theorem neg_def {n : ℕ} (φ : NIFormula L α n) : φ.neg = φ.imp .bot := rfl

/-- Negation on `NIFormula` is injective. -/
@[simp] theorem neg_inj {n : ℕ} {φ ψ : NIFormula L α n} : φ.neg = ψ.neg ↔ φ = ψ := by
  simp [neg_def]

/-- Verum `⊤`, defined as `⊥ → ⊥`. -/
def top {n : ℕ} : NIFormula L α n := .imp .bot .bot

/-- Definitional unfolding lemma for `NIFormula.top`. -/
theorem top_def {n : ℕ} : (top : NIFormula L α n) = .imp .bot .bot := rfl

/-- Bi-implication `φ ↔ ψ`, defined as `(φ → ψ) ∧ (ψ → φ)`. -/
def iff {n : ℕ} (φ ψ : NIFormula L α n) : NIFormula L α n := .and (.imp φ ψ) (.imp ψ φ)

/-- Definitional unfolding lemma for `NIFormula.iff`. -/
theorem iff_def {n : ℕ} (φ ψ : NIFormula L α n) :
    φ.iff ψ = .and (.imp φ ψ) (.imp ψ φ) := rfl

/-- Holds when an `NIFormula` contains no universal quantifiers (`all`). -/
def IsAllFree : ∀ {n : ℕ}, NIFormula L α n → Prop
  | _, .atom _ _ => True
  | _, .bot => True
  | _, .and φ ψ => φ.IsAllFree ∧ ψ.IsAllFree
  | _, .or φ ψ => φ.IsAllFree ∧ ψ.IsAllFree
  | _, .imp φ ψ => φ.IsAllFree ∧ ψ.IsAllFree
  | _, .all _ => False
  | _, .ex φ => φ.IsAllFree

@[simp] theorem isAllFree_atom {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : (atom R ts : NIFormula L α n).IsAllFree := trivial
@[simp] theorem isAllFree_bot {n : ℕ} : (bot : NIFormula L α n).IsAllFree := trivial
@[simp] theorem isAllFree_and {n : ℕ} (φ ψ : NIFormula L α n) :
    (φ.and ψ).IsAllFree ↔ φ.IsAllFree ∧ ψ.IsAllFree := Iff.rfl
@[simp] theorem isAllFree_or {n : ℕ} (φ ψ : NIFormula L α n) :
    (φ.or ψ).IsAllFree ↔ φ.IsAllFree ∧ ψ.IsAllFree := Iff.rfl
@[simp] theorem isAllFree_imp {n : ℕ} (φ ψ : NIFormula L α n) :
    (φ.imp ψ).IsAllFree ↔ φ.IsAllFree ∧ ψ.IsAllFree := Iff.rfl
@[simp] theorem isAllFree_all {n : ℕ} (φ : NIFormula L α (n + 1)) :
    (all φ).IsAllFree ↔ False := Iff.rfl
@[simp] theorem isAllFree_ex {n : ℕ} (φ : NIFormula L α (n + 1)) :
    (ex φ).IsAllFree ↔ φ.IsAllFree := Iff.rfl
@[simp] theorem isAllFree_neg {n : ℕ} (φ : NIFormula L α n) :
    φ.neg.IsAllFree ↔ φ.IsAllFree := by simp [neg_def]

/-- Simultaneous substitution for the `n` bound variables of an `NIFormula`. -/
def substBound {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)) (φ : NIFormula L α n) :
    NIFormula L α m :=
  match φ with
  | .atom R ts => .atom R fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)
  | .bot => .bot
  | .and φ ψ => .and (φ.substBound σ) (ψ.substBound σ)
  | .or φ ψ => .or (φ.substBound σ) (ψ.substBound σ)
  | .imp φ ψ => .imp (φ.substBound σ) (ψ.substBound σ)
  | .all φ => .all (φ.substBound (liftSubst σ))
  | .ex φ => .ex (φ.substBound (liftSubst σ))

@[simp] theorem substBound_atom {n m l : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts).substBound σ =
      atom R fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ) := rfl
@[simp] theorem substBound_bot {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (bot : NIFormula L α n).substBound σ = bot := rfl
@[simp] theorem substBound_and {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (φ ψ : NIFormula L α n) : (φ.and ψ).substBound σ = (φ.substBound σ).and (ψ.substBound σ) := rfl
@[simp] theorem substBound_or {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (φ ψ : NIFormula L α n) : (φ.or ψ).substBound σ = (φ.substBound σ).or (ψ.substBound σ) := rfl
@[simp] theorem substBound_imp {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (φ ψ : NIFormula L α n) : (φ.imp ψ).substBound σ = (φ.substBound σ).imp (ψ.substBound σ) := rfl
@[simp] theorem substBound_all {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (φ : NIFormula L α (n + 1)) : (all φ).substBound σ = all (φ.substBound (liftSubst σ)) := rfl
@[simp] theorem substBound_ex {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (φ : NIFormula L α (n + 1)) : (ex φ).substBound σ = ex (φ.substBound (liftSubst σ)) := rfl
@[simp] theorem substBound_neg {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (φ : NIFormula L α n) : φ.neg.substBound σ = (φ.substBound σ).neg := rfl

/-- Substituting each bound variable by itself leaves an `NIFormula` unchanged. -/
theorem substBound_id {n : ℕ} (φ : NIFormula L α n) :
    φ.substBound (fun i ↦ &i) = φ := by
  induction φ with
  | atom R ts =>
    simp only [substBound_atom]
    exact congrArg (atom R) (funext fun i ↦ term_subst_var_sum (ts i))
  | bot => rfl
  | and _ _ ih₁ ih₂ => simp only [substBound_and, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [substBound_or, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp only [substBound_imp, ih₁, ih₂]
  | all _ ih => simp only [substBound_all, liftSubst_var, ih]
  | ex _ ih => simp only [substBound_ex, liftSubst_var, ih]

/-- Two consecutive bound-variable substitutions compose into a single `substBound`. -/
theorem substBound_substBound {n m k : ℕ} (φ : NIFormula L α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) (τ : Fin m → L.Term (α ⊕ Fin k)) :
    (φ.substBound σ).substBound τ =
      φ.substBound (fun i ↦ (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) := by
  induction φ generalizing m k with
  | atom R ts =>
    simp only [substBound_atom, term_subst_subst]
    congr 1; funext i; congr 1; funext x; cases x <;> rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih, liftSubst_subst_comp]

@[simp] theorem isAllFree_substBound {n m : ℕ} (φ : NIFormula L α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) : (φ.substBound σ).IsAllFree ↔ φ.IsAllFree := by
  induction φ generalizing m with
  | atom | bot | all => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ ih => simp [ih]

/-- Shifts an `NIFormula` into a context with one fresh outermost bound variable. -/
def weakenLast {n : ℕ} (φ : NIFormula L α n) : NIFormula L α (n + 1) :=
  φ.substBound (fun i ↦ &(Fin.castSucc i))

/-- Definitional unfolding lemma for `NIFormula.weakenLast`. -/
theorem weakenLast_def {n : ℕ} (φ : NIFormula L α n) :
    φ.weakenLast = φ.substBound (fun i ↦ &(Fin.castSucc i)) := rfl

/-- Instantiates the outermost bound variable `Fin.last n` of an `NIFormula` with `t`. -/
def substLast {n : ℕ} (φ : NIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) : NIFormula L α n :=
  φ.substBound (Fin.snoc (fun i ↦ &i) t)

/-- Definitional unfolding lemma for `NIFormula.substLast`. -/
theorem substLast_def {n : ℕ} (φ : NIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    φ.substLast t = φ.substBound (Fin.snoc (fun i ↦ &i) t) := rfl

/-- Inserts a fresh bound variable immediately below the outermost bound variable `Fin.last n`. -/
def liftLast {n : ℕ} (φ : NIFormula L α (n + 1)) : NIFormula L α (n + 2) :=
  φ.substBound (liftSubst (fun i ↦ &(Fin.castSucc i)))

/-- Definitional unfolding lemma for `NIFormula.liftLast`. -/
theorem liftLast_def {n : ℕ} (φ : NIFormula L α (n + 1)) :
    φ.liftLast = φ.substBound (liftSubst (fun i ↦ &(Fin.castSucc i))) := rfl

@[simp] theorem weakenLast_atom {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts).weakenLast = atom R fun i ↦ (ts i).relabel (Sum.map id Fin.castSucc) := by
  simp [weakenLast_def, term_subst_castSucc]
@[simp] theorem weakenLast_bot {n : ℕ} : (bot : NIFormula L α n).weakenLast = bot := rfl
@[simp] theorem weakenLast_and {n : ℕ} (φ ψ : NIFormula L α n) :
    (φ.and ψ).weakenLast = φ.weakenLast.and ψ.weakenLast := rfl
@[simp] theorem weakenLast_or {n : ℕ} (φ ψ : NIFormula L α n) :
    (φ.or ψ).weakenLast = φ.weakenLast.or ψ.weakenLast := rfl
@[simp] theorem weakenLast_imp {n : ℕ} (φ ψ : NIFormula L α n) :
    (φ.imp ψ).weakenLast = φ.weakenLast.imp ψ.weakenLast := rfl
@[simp] theorem weakenLast_neg {n : ℕ} (φ : NIFormula L α n) :
    φ.neg.weakenLast = φ.weakenLast.neg := rfl
@[simp] theorem weakenLast_all {n : ℕ} (φ : NIFormula L α (n + 1)) :
    (all φ).weakenLast = all φ.liftLast := rfl
@[simp] theorem weakenLast_ex {n : ℕ} (φ : NIFormula L α (n + 1)) :
    (ex φ).weakenLast = ex φ.liftLast := rfl
@[simp] theorem isAllFree_weakenLast {n : ℕ} (φ : NIFormula L α n) :
    φ.weakenLast.IsAllFree ↔ φ.IsAllFree := isAllFree_substBound ..

@[simp] theorem substLast_bot {n : ℕ} (t : L.Term (α ⊕ Fin n)) :
    (bot : NIFormula L α (n + 1)).substLast t = bot := rfl
@[simp] theorem substLast_and {n : ℕ} (φ ψ : NIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.and ψ).substLast t = (φ.substLast t).and (ψ.substLast t) := rfl
@[simp] theorem substLast_or {n : ℕ} (φ ψ : NIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.or ψ).substLast t = (φ.substLast t).or (ψ.substLast t) := rfl
@[simp] theorem substLast_imp {n : ℕ} (φ ψ : NIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.imp ψ).substLast t = (φ.substLast t).imp (ψ.substLast t) := rfl
@[simp] theorem substLast_neg {n : ℕ} (φ : NIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    φ.neg.substLast t = (φ.substLast t).neg := rfl
@[simp] theorem substLast_all {n : ℕ} (φ : NIFormula L α (n + 2)) (t : L.Term (α ⊕ Fin n)) :
    (all φ).substLast t = all (φ.substBound (liftSubst (Fin.snoc (fun i ↦ &i) t))) := rfl
@[simp] theorem substLast_ex {n : ℕ} (φ : NIFormula L α (n + 2)) (t : L.Term (α ⊕ Fin n)) :
    (ex φ).substLast t = ex (φ.substBound (liftSubst (Fin.snoc (fun i ↦ &i) t))) := rfl
@[simp] theorem isAllFree_substLast {n : ℕ} (φ : NIFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) : (φ.substLast t).IsAllFree ↔ φ.IsAllFree := isAllFree_substBound ..

/-- Substituting into a freshly weakened `NIFormula` cancels the weakening. -/
@[simp] theorem substLast_weakenLast {n : ℕ} (φ : NIFormula L α n) (t : L.Term (α ⊕ Fin n)) :
    φ.weakenLast.substLast t = φ := by
  simp only [weakenLast_def, substLast_def, substBound_substBound]; convert φ.substBound_id; simp

private theorem substLast_liftSubst {n m : ℕ} (φ : NIFormula L α (n + 1))
    (σ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin m)) :
    (φ.substBound (liftSubst σ)).substLast t = φ.substBound (Fin.snoc σ t) := by
  simp only [substLast_def, substBound_substBound]; congr 1; funext j
  cases j using Fin.lastCases with
  | cast i => simp only [liftSubst_castSucc, term_subst_snoc_castSucc, Fin.snoc_castSucc]
  | last => simp

/-- Substituting `&(Fin.last n)` for the outermost variable after `liftLast` yields `φ`. -/
theorem substLast_liftLast_last {n : ℕ} (φ : NIFormula L α (n + 1)) :
    φ.liftLast.substLast (&(Fin.last n)) = φ := by
  rw [liftLast_def, substLast_liftSubst]
  refine (congrArg (fun τ ↦ φ.substBound τ) ?_).trans φ.substBound_id
  funext j; cases j using Fin.lastCases <;> simp

/-- `substLast` commutes with `substBound` via `liftSubst`. -/
theorem substLast_substBound {n m : ℕ} (φ : NIFormula L α (n + 1))
    (σ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substBound (liftSubst σ)).substLast (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) =
      (φ.substLast t).substBound σ := by
  rw [substLast_liftSubst, substLast_def, substBound_substBound]
  congr 1; funext j; cases j using Fin.lastCases <;> simp

/-- `weakenLast` commutes with `substBound` via `liftSubst`. -/
theorem weakenLast_substBound {n m : ℕ} (φ : NIFormula L α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).weakenLast = φ.weakenLast.substBound (liftSubst σ) := by
  simp only [weakenLast_def, substBound_substBound]; congr 1; funext i; simp [term_subst_castSucc]

/-- Relabels the free variables of an `NIFormula` along `f : α → β`. -/
def relabelFree (f : α → β) {n : ℕ} (φ : NIFormula L α n) : NIFormula L β n :=
  match φ with
  | .atom R ts => .atom R fun i ↦ (ts i).relabel (Sum.map f id)
  | .bot => .bot
  | .and φ ψ => .and (φ.relabelFree f) (ψ.relabelFree f)
  | .or φ ψ => .or (φ.relabelFree f) (ψ.relabelFree f)
  | .imp φ ψ => .imp (φ.relabelFree f) (ψ.relabelFree f)
  | .all φ => .all (φ.relabelFree f)
  | .ex φ => .ex (φ.relabelFree f)

@[simp] theorem relabelFree_atom {n l : ℕ} (f : α → β) (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts).relabelFree f = atom R fun i ↦ (ts i).relabel (Sum.map f id) := rfl
@[simp] theorem relabelFree_bot {n : ℕ} (f : α → β) :
    (bot : NIFormula L α n).relabelFree f = bot := rfl
@[simp] theorem relabelFree_and {n : ℕ} (f : α → β) (φ ψ : NIFormula L α n) :
    (φ.and ψ).relabelFree f = (φ.relabelFree f).and (ψ.relabelFree f) := rfl
@[simp] theorem relabelFree_or {n : ℕ} (f : α → β) (φ ψ : NIFormula L α n) :
    (φ.or ψ).relabelFree f = (φ.relabelFree f).or (ψ.relabelFree f) := rfl
@[simp] theorem relabelFree_imp {n : ℕ} (f : α → β) (φ ψ : NIFormula L α n) :
    (φ.imp ψ).relabelFree f = (φ.relabelFree f).imp (ψ.relabelFree f) := rfl
@[simp] theorem relabelFree_all {n : ℕ} (f : α → β) (φ : NIFormula L α (n + 1)) :
    (all φ).relabelFree f = all (φ.relabelFree f) := rfl
@[simp] theorem relabelFree_ex {n : ℕ} (f : α → β) (φ : NIFormula L α (n + 1)) :
    (ex φ).relabelFree f = ex (φ.relabelFree f) := rfl
@[simp] theorem relabelFree_neg {n : ℕ} (f : α → β) (φ : NIFormula L α n) :
    φ.neg.relabelFree f = (φ.relabelFree f).neg := rfl

/-- Inner recursive kernel of Kuroda's negative translation, double-negating bodies of `∀`. -/
def kurodaInner : ∀ {n : ℕ}, NIFormula L α n → NIFormula L α n
  | _, .atom R ts => .atom R ts
  | _, .bot => .bot
  | _, .and φ ψ => .and φ.kurodaInner ψ.kurodaInner
  | _, .or φ ψ => .or φ.kurodaInner ψ.kurodaInner
  | _, .imp φ ψ => .imp φ.kurodaInner ψ.kurodaInner
  | _, .all φ => .all φ.kurodaInner.neg.neg
  | _, .ex φ => .ex φ.kurodaInner

@[simp] theorem kurodaInner_atom {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : (atom R ts : NIFormula L α n).kurodaInner = atom R ts :=
  rfl
@[simp] theorem kurodaInner_bot {n : ℕ} : (bot : NIFormula L α n).kurodaInner = bot := rfl
@[simp] theorem kurodaInner_and {n : ℕ} (φ ψ : NIFormula L α n) :
    (φ.and ψ).kurodaInner = φ.kurodaInner.and ψ.kurodaInner := rfl
@[simp] theorem kurodaInner_or {n : ℕ} (φ ψ : NIFormula L α n) :
    (φ.or ψ).kurodaInner = φ.kurodaInner.or ψ.kurodaInner := rfl
@[simp] theorem kurodaInner_imp {n : ℕ} (φ ψ : NIFormula L α n) :
    (φ.imp ψ).kurodaInner = φ.kurodaInner.imp ψ.kurodaInner := rfl
@[simp] theorem kurodaInner_all {n : ℕ} (φ : NIFormula L α (n + 1)) :
    (all φ).kurodaInner = all φ.kurodaInner.neg.neg := rfl
@[simp] theorem kurodaInner_ex {n : ℕ} (φ : NIFormula L α (n + 1)) :
    (ex φ).kurodaInner = ex φ.kurodaInner := rfl
@[simp] theorem kurodaInner_neg {n : ℕ} (φ : NIFormula L α n) :
    φ.neg.kurodaInner = φ.kurodaInner.neg := rfl

/-- Kuroda's inner translation commutes with bound-variable substitution. -/
theorem kurodaInner_substBound {n m : ℕ} (φ : NIFormula L α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).kurodaInner = φ.kurodaInner.substBound σ := by
  induction φ generalizing m with
  | atom | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]

/-- Kuroda's inner translation commutes with `weakenLast`. -/
theorem kurodaInner_weakenLast {n : ℕ} (φ : NIFormula L α n) :
    φ.weakenLast.kurodaInner = φ.kurodaInner.weakenLast := by
  simp only [weakenLast_def, kurodaInner_substBound]

/-- Kuroda's inner translation commutes with `substLast`. -/
theorem kurodaInner_substLast {n : ℕ} (φ : NIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substLast t).kurodaInner = φ.kurodaInner.substLast t := by
  simp only [substLast_def, kurodaInner_substBound]

/-- On `∀`-free formulas, `kurodaInner` is the identity. -/
theorem kurodaInner_eq_self_of_isAllFree {n : ℕ} {φ : NIFormula L α n} (h : φ.IsAllFree) :
    φ.kurodaInner = φ := by
  induction φ with
  | atom | bot => rfl
  | and _ _ ih₁ ih₂ => simp only [isAllFree_and] at h; simp [ih₁ h.1, ih₂ h.2]
  | or _ _ ih₁ ih₂ => simp only [isAllFree_or] at h; simp [ih₁ h.1, ih₂ h.2]
  | imp _ _ ih₁ ih₂ => simp only [isAllFree_imp] at h; simp [ih₁ h.1, ih₂ h.2]
  | all => simp at h
  | ex _ ih => exact congrArg ex (ih h)

/-- Kuroda's negative translation `¬¬(kurodaInner φ)`. -/
def kuroda {n : ℕ} (φ : NIFormula L α n) : NIFormula L α n := φ.kurodaInner.neg.neg

/-- Definitional unfolding lemma for `NIFormula.kuroda`. -/
theorem kuroda_def {n : ℕ} (φ : NIFormula L α n) : φ.kuroda = φ.kurodaInner.neg.neg := rfl

/-- On `∀`-free formulas, Kuroda's translation is simply double negation. -/
theorem kuroda_eq_double_neg_of_isAllFree {n : ℕ} {φ : NIFormula L α n} (h : φ.IsAllFree) :
    φ.kuroda = φ.neg.neg := by
  rw [kuroda_def, kurodaInner_eq_self_of_isAllFree h]

end NIFormula

/-- First-order formulas of Prawitz's ecumenical system `NE` with neutral `⊥`, `∧`, `∀` and
mode-indexed atomic predicates, `∨`, `→`, and `∃`. -/
inductive NEFormula (L : Language.{u, v}) (α : Type w) : ℕ → Type (max u v w)
  | atom {n l : ℕ} (m : Mode) (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      NEFormula L α n
  | bot {n : ℕ} : NEFormula L α n
  | and {n : ℕ} (φ ψ : NEFormula L α n) : NEFormula L α n
  | or {n : ℕ} (m : Mode) (φ ψ : NEFormula L α n) : NEFormula L α n
  | imp {n : ℕ} (m : Mode) (φ ψ : NEFormula L α n) : NEFormula L α n
  | all {n : ℕ} (φ : NEFormula L α (n + 1)) : NEFormula L α n
  | ex {n : ℕ} (m : Mode) (φ : NEFormula L α (n + 1)) : NEFormula L α n

namespace NEFormula

instance {n : ℕ} : Inhabited (NEFormula L α n) := ⟨.bot⟩

/-- Neutral negation `¬φ`, defined via intuitionistic implication as `φ →_i ⊥`. -/
def neg {n : ℕ} (φ : NEFormula L α n) : NEFormula L α n := φ.imp .int .bot

/-- Definitional unfolding lemma for `NEFormula.neg`. -/
theorem neg_def {n : ℕ} (φ : NEFormula L α n) : φ.neg = φ.imp .int .bot := rfl

/-- Negation on `NEFormula` is injective. -/
@[simp] theorem neg_inj {n : ℕ} {φ ψ : NEFormula L α n} : φ.neg = ψ.neg ↔ φ = ψ := by
  simp [neg_def]

/-- Holds when the outermost operator of an `NEFormula` is classical (`.class`). -/
def IsClassicalMainOp : ∀ {n : ℕ}, NEFormula L α n → Prop
  | _, .atom m _ _ => m = .class
  | _, .bot => False
  | _, .and _ _ => False
  | _, .or m _ _ => m = .class
  | _, .imp m _ _ => m = .class
  | _, .all _ => False
  | _, .ex m _ => m = .class

@[simp] theorem isClassicalMainOp_atom {n l : ℕ} (m : Mode) (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom m R ts : NEFormula L α n).IsClassicalMainOp ↔ m = .class := Iff.rfl
@[simp] theorem isClassicalMainOp_bot {n : ℕ} :
    (bot : NEFormula L α n).IsClassicalMainOp ↔ False := Iff.rfl
@[simp] theorem isClassicalMainOp_and {n : ℕ} (φ ψ : NEFormula L α n) :
    (φ.and ψ).IsClassicalMainOp ↔ False := Iff.rfl
@[simp] theorem isClassicalMainOp_or {n : ℕ} (m : Mode) (φ ψ : NEFormula L α n) :
    (or m φ ψ).IsClassicalMainOp ↔ m = .class := Iff.rfl
@[simp] theorem isClassicalMainOp_imp {n : ℕ} (m : Mode) (φ ψ : NEFormula L α n) :
    (imp m φ ψ).IsClassicalMainOp ↔ m = .class := Iff.rfl
@[simp] theorem isClassicalMainOp_all {n : ℕ} (φ : NEFormula L α (n + 1)) :
    (all φ).IsClassicalMainOp ↔ False := Iff.rfl
@[simp] theorem isClassicalMainOp_ex {n : ℕ} (m : Mode) (φ : NEFormula L α (n + 1)) :
    (ex m φ).IsClassicalMainOp ↔ m = .class := Iff.rfl
@[simp] theorem isClassicalMainOp_neg {n : ℕ} (φ : NEFormula L α n) :
    φ.neg.IsClassicalMainOp ↔ False := by simp [neg_def]

/-- Replaces a classical main operator at the root of an `NEFormula` by its intuitionistic
counterpart, leaving subformulas and neutral operators unchanged (`C*`). -/
def replaceMainClassicalOp : ∀ {n : ℕ}, NEFormula L α n → NEFormula L α n
  | _, .atom _ R ts => .atom .int R ts
  | _, .bot => .bot
  | _, .and φ ψ => .and φ ψ
  | _, .or _ φ ψ => .or .int φ ψ
  | _, .imp _ φ ψ => .imp .int φ ψ
  | _, .all φ => .all φ
  | _, .ex _ φ => .ex .int φ

@[simp] theorem replaceMainClassicalOp_atom {n l : ℕ} (m : Mode) (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom m R ts : NEFormula L α n).replaceMainClassicalOp = atom .int R ts := rfl
@[simp] theorem replaceMainClassicalOp_bot {n : ℕ} :
    (bot : NEFormula L α n).replaceMainClassicalOp = bot := rfl
@[simp] theorem replaceMainClassicalOp_and {n : ℕ} (φ ψ : NEFormula L α n) :
    (φ.and ψ).replaceMainClassicalOp = φ.and ψ := rfl
@[simp] theorem replaceMainClassicalOp_or {n : ℕ} (m : Mode) (φ ψ : NEFormula L α n) :
    (or m φ ψ).replaceMainClassicalOp = or .int φ ψ := rfl
@[simp] theorem replaceMainClassicalOp_imp {n : ℕ} (m : Mode) (φ ψ : NEFormula L α n) :
    (imp m φ ψ).replaceMainClassicalOp = imp .int φ ψ := rfl
@[simp] theorem replaceMainClassicalOp_all {n : ℕ} (φ : NEFormula L α (n + 1)) :
    (all φ).replaceMainClassicalOp = all φ := rfl
@[simp] theorem replaceMainClassicalOp_ex {n : ℕ} (m : Mode) (φ : NEFormula L α (n + 1)) :
    (ex m φ).replaceMainClassicalOp = ex .int φ := rfl
@[simp] theorem replaceMainClassicalOp_neg {n : ℕ} (φ : NEFormula L α n) :
    φ.neg.replaceMainClassicalOp = φ.neg := rfl

/-- Simultaneous substitution for the `n` bound variables of an `NEFormula`. -/
def substBound {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)) (φ : NEFormula L α n) :
    NEFormula L α m :=
  match φ with
  | .atom md R ts => .atom md R fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)
  | .bot => .bot
  | .and φ ψ => .and (φ.substBound σ) (ψ.substBound σ)
  | .or md φ ψ => .or md (φ.substBound σ) (ψ.substBound σ)
  | .imp md φ ψ => .imp md (φ.substBound σ) (ψ.substBound σ)
  | .all φ => .all (φ.substBound (liftSubst σ))
  | .ex md φ => .ex md (φ.substBound (liftSubst σ))

@[simp] theorem substBound_atom {n m l : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (md : Mode) (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom md R ts).substBound σ =
      atom md R fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ) := rfl
@[simp] theorem substBound_bot {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (bot : NEFormula L α n).substBound σ = bot := rfl
@[simp] theorem substBound_and {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (φ ψ : NEFormula L α n) : (φ.and ψ).substBound σ = (φ.substBound σ).and (ψ.substBound σ) := rfl
@[simp] theorem substBound_or {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (md : Mode) (φ ψ : NEFormula L α n) :
    (or md φ ψ).substBound σ = or md (φ.substBound σ) (ψ.substBound σ) := rfl
@[simp] theorem substBound_imp {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (md : Mode) (φ ψ : NEFormula L α n) :
    (imp md φ ψ).substBound σ = imp md (φ.substBound σ) (ψ.substBound σ) := rfl
@[simp] theorem substBound_all {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (φ : NEFormula L α (n + 1)) : (all φ).substBound σ = all (φ.substBound (liftSubst σ)) := rfl
@[simp] theorem substBound_ex {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (md : Mode) (φ : NEFormula L α (n + 1)) :
    (ex md φ).substBound σ = ex md (φ.substBound (liftSubst σ)) := rfl
@[simp] theorem substBound_neg {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
    (φ : NEFormula L α n) : φ.neg.substBound σ = (φ.substBound σ).neg := rfl

/-- Substituting each bound variable by itself leaves an `NEFormula` unchanged. -/
theorem substBound_id {n : ℕ} (φ : NEFormula L α n) :
    φ.substBound (fun i ↦ &i) = φ := by
  induction φ with
  | atom _ R ts =>
    simp only [substBound_atom]
    exact congrArg (atom _ R) (funext fun i ↦ term_subst_var_sum (ts i))
  | bot => rfl
  | and _ _ ih₁ ih₂ => simp only [substBound_and, ih₁, ih₂]
  | or _ _ _ ih₁ ih₂ => simp only [substBound_or, ih₁, ih₂]
  | imp _ _ _ ih₁ ih₂ => simp only [substBound_imp, ih₁, ih₂]
  | all _ ih => simp only [substBound_all, liftSubst_var, ih]
  | ex _ _ ih => simp only [substBound_ex, liftSubst_var, ih]

/-- Two consecutive bound-variable substitutions compose into a single `substBound`. -/
theorem substBound_substBound {n m k : ℕ} (φ : NEFormula L α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) (τ : Fin m → L.Term (α ⊕ Fin k)) :
    (φ.substBound σ).substBound τ =
      φ.substBound (fun i ↦ (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) := by
  induction φ generalizing m k with
  | atom md R ts =>
    simp only [substBound_atom, term_subst_subst]
    congr 1; funext i; congr 1; funext x; cases x <;> rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ _ ih₁ ih₂ | imp _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ _ ih => simp [ih, liftSubst_subst_comp]

/-- Shifts an `NEFormula` into a context with one fresh outermost bound variable. -/
def weakenLast {n : ℕ} (φ : NEFormula L α n) : NEFormula L α (n + 1) :=
  φ.substBound (fun i ↦ &(Fin.castSucc i))

/-- Definitional unfolding lemma for `NEFormula.weakenLast`. -/
theorem weakenLast_def {n : ℕ} (φ : NEFormula L α n) :
    φ.weakenLast = φ.substBound (fun i ↦ &(Fin.castSucc i)) := rfl

/-- Instantiates the outermost bound variable `Fin.last n` of an `NEFormula` with `t`. -/
def substLast {n : ℕ} (φ : NEFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) : NEFormula L α n :=
  φ.substBound (Fin.snoc (fun i ↦ &i) t)

/-- Definitional unfolding lemma for `NEFormula.substLast`. -/
theorem substLast_def {n : ℕ} (φ : NEFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    φ.substLast t = φ.substBound (Fin.snoc (fun i ↦ &i) t) := rfl

/-- Inserts a fresh bound variable immediately below the outermost bound variable `Fin.last n`. -/
def liftLast {n : ℕ} (φ : NEFormula L α (n + 1)) : NEFormula L α (n + 2) :=
  φ.substBound (liftSubst (fun i ↦ &(Fin.castSucc i)))

/-- Definitional unfolding lemma for `NEFormula.liftLast`. -/
theorem liftLast_def {n : ℕ} (φ : NEFormula L α (n + 1)) :
    φ.liftLast = φ.substBound (liftSubst (fun i ↦ &(Fin.castSucc i))) := rfl

@[simp] theorem weakenLast_atom {n l : ℕ} (md : Mode) (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom md R ts).weakenLast =
      atom md R fun i ↦ (ts i).relabel (Sum.map id Fin.castSucc) := by
  simp [weakenLast_def, term_subst_castSucc]
@[simp] theorem weakenLast_bot {n : ℕ} : (bot : NEFormula L α n).weakenLast = bot := rfl
@[simp] theorem weakenLast_and {n : ℕ} (φ ψ : NEFormula L α n) :
    (φ.and ψ).weakenLast = φ.weakenLast.and ψ.weakenLast := rfl
@[simp] theorem weakenLast_or {n : ℕ} (md : Mode) (φ ψ : NEFormula L α n) :
    (or md φ ψ).weakenLast = or md φ.weakenLast ψ.weakenLast := rfl
@[simp] theorem weakenLast_imp {n : ℕ} (md : Mode) (φ ψ : NEFormula L α n) :
    (imp md φ ψ).weakenLast = imp md φ.weakenLast ψ.weakenLast := rfl
@[simp] theorem weakenLast_neg {n : ℕ} (φ : NEFormula L α n) :
    φ.neg.weakenLast = φ.weakenLast.neg := rfl
@[simp] theorem weakenLast_all {n : ℕ} (φ : NEFormula L α (n + 1)) :
    (all φ).weakenLast = all φ.liftLast := rfl
@[simp] theorem weakenLast_ex {n : ℕ} (md : Mode) (φ : NEFormula L α (n + 1)) :
    (ex md φ).weakenLast = ex md φ.liftLast := rfl

@[simp] theorem substLast_bot {n : ℕ} (t : L.Term (α ⊕ Fin n)) :
    (bot : NEFormula L α (n + 1)).substLast t = bot := rfl
@[simp] theorem substLast_and {n : ℕ} (φ ψ : NEFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.and ψ).substLast t = (φ.substLast t).and (ψ.substLast t) := rfl
@[simp] theorem substLast_or {n : ℕ} (md : Mode) (φ ψ : NEFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) :
    (or md φ ψ).substLast t = or md (φ.substLast t) (ψ.substLast t) := rfl
@[simp] theorem substLast_imp {n : ℕ} (md : Mode) (φ ψ : NEFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) :
    (imp md φ ψ).substLast t = imp md (φ.substLast t) (ψ.substLast t) := rfl
@[simp] theorem substLast_neg {n : ℕ} (φ : NEFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    φ.neg.substLast t = (φ.substLast t).neg := rfl
@[simp] theorem substLast_all {n : ℕ} (φ : NEFormula L α (n + 2)) (t : L.Term (α ⊕ Fin n)) :
    (all φ).substLast t = all (φ.substBound (liftSubst (Fin.snoc (fun i ↦ &i) t))) := rfl
@[simp] theorem substLast_ex {n : ℕ} (md : Mode) (φ : NEFormula L α (n + 2))
    (t : L.Term (α ⊕ Fin n)) :
    (ex md φ).substLast t = ex md (φ.substBound (liftSubst (Fin.snoc (fun i ↦ &i) t))) := rfl

/-- Substituting into a freshly weakened `NEFormula` cancels the weakening. -/
@[simp] theorem substLast_weakenLast {n : ℕ} (φ : NEFormula L α n) (t : L.Term (α ⊕ Fin n)) :
    φ.weakenLast.substLast t = φ := by
  simp only [weakenLast_def, substLast_def, substBound_substBound]; convert φ.substBound_id; simp

private theorem substLast_liftSubst {n m : ℕ} (φ : NEFormula L α (n + 1))
    (σ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin m)) :
    (φ.substBound (liftSubst σ)).substLast t = φ.substBound (Fin.snoc σ t) := by
  simp only [substLast_def, substBound_substBound]; congr 1; funext j
  cases j using Fin.lastCases with
  | cast i => simp only [liftSubst_castSucc, term_subst_snoc_castSucc, Fin.snoc_castSucc]
  | last => simp

/-- Substituting `&(Fin.last n)` for the outermost variable after `liftLast` yields `φ`. -/
theorem substLast_liftLast_last {n : ℕ} (φ : NEFormula L α (n + 1)) :
    φ.liftLast.substLast (&(Fin.last n)) = φ := by
  rw [liftLast_def, substLast_liftSubst]
  refine (congrArg (fun τ ↦ φ.substBound τ) ?_).trans φ.substBound_id
  funext j; cases j using Fin.lastCases <;> simp

/-- `substLast` commutes with `substBound` via `liftSubst`. -/
theorem substLast_substBound {n m : ℕ} (φ : NEFormula L α (n + 1))
    (σ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substBound (liftSubst σ)).substLast (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) =
      (φ.substLast t).substBound σ := by
  rw [substLast_liftSubst, substLast_def, substBound_substBound]
  congr 1; funext j; cases j using Fin.lastCases <;> simp

/-- `weakenLast` commutes with `substBound` via `liftSubst`. -/
theorem weakenLast_substBound {n m : ℕ} (φ : NEFormula L α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).weakenLast = φ.weakenLast.substBound (liftSubst σ) := by
  simp only [weakenLast_def, substBound_substBound]; congr 1; funext i; simp [term_subst_castSucc]

/-- Relabels the free variables of an `NEFormula` along `f : α → β`. -/
def relabelFree (f : α → β) {n : ℕ} (φ : NEFormula L α n) : NEFormula L β n :=
  match φ with
  | .atom md R ts => .atom md R fun i ↦ (ts i).relabel (Sum.map f id)
  | .bot => .bot
  | .and φ ψ => .and (φ.relabelFree f) (ψ.relabelFree f)
  | .or md φ ψ => .or md (φ.relabelFree f) (ψ.relabelFree f)
  | .imp md φ ψ => .imp md (φ.relabelFree f) (ψ.relabelFree f)
  | .all φ => .all (φ.relabelFree f)
  | .ex md φ => .ex md (φ.relabelFree f)

@[simp] theorem relabelFree_atom {n l : ℕ} (f : α → β) (md : Mode) (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom md R ts).relabelFree f = atom md R fun i ↦ (ts i).relabel (Sum.map f id) := rfl
@[simp] theorem relabelFree_bot {n : ℕ} (f : α → β) :
    (bot : NEFormula L α n).relabelFree f = bot := rfl
@[simp] theorem relabelFree_and {n : ℕ} (f : α → β) (φ ψ : NEFormula L α n) :
    (φ.and ψ).relabelFree f = (φ.relabelFree f).and (ψ.relabelFree f) := rfl
@[simp] theorem relabelFree_or {n : ℕ} (f : α → β) (md : Mode) (φ ψ : NEFormula L α n) :
    (or md φ ψ).relabelFree f = or md (φ.relabelFree f) (ψ.relabelFree f) := rfl
@[simp] theorem relabelFree_imp {n : ℕ} (f : α → β) (md : Mode) (φ ψ : NEFormula L α n) :
    (imp md φ ψ).relabelFree f = imp md (φ.relabelFree f) (ψ.relabelFree f) := rfl
@[simp] theorem relabelFree_all {n : ℕ} (f : α → β) (φ : NEFormula L α (n + 1)) :
    (all φ).relabelFree f = all (φ.relabelFree f) := rfl
@[simp] theorem relabelFree_ex {n : ℕ} (f : α → β) (md : Mode) (φ : NEFormula L α (n + 1)) :
    (ex md φ).relabelFree f = ex md (φ.relabelFree f) := rfl
@[simp] theorem relabelFree_neg {n : ℕ} (f : α → β) (φ : NEFormula L α n) :
    φ.neg.relabelFree f = (φ.relabelFree f).neg := rfl

end NEFormula

namespace NIFormula

/-- Embeds a standard first-order formula into `NEFormula` using intuitionistic operators. -/
def toNE : ∀ {n : ℕ}, NIFormula L α n → NEFormula L α n
  | _, .atom R ts => .atom .int R ts
  | _, .bot => .bot
  | _, .and φ ψ => .and φ.toNE ψ.toNE
  | _, .or φ ψ => .or .int φ.toNE ψ.toNE
  | _, .imp φ ψ => .imp .int φ.toNE ψ.toNE
  | _, .all φ => .all φ.toNE
  | _, .ex φ => .ex .int φ.toNE

@[simp] theorem toNE_atom {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts : NIFormula L α n).toNE = .atom .int R ts := rfl
@[simp] theorem toNE_bot {n : ℕ} : (bot : NIFormula L α n).toNE = .bot := rfl
@[simp] theorem toNE_and {n : ℕ} (φ ψ : NIFormula L α n) :
    (φ.and ψ).toNE = .and φ.toNE ψ.toNE := rfl
@[simp] theorem toNE_or {n : ℕ} (φ ψ : NIFormula L α n) :
    (φ.or ψ).toNE = .or .int φ.toNE ψ.toNE := rfl
@[simp] theorem toNE_imp {n : ℕ} (φ ψ : NIFormula L α n) :
    (φ.imp ψ).toNE = .imp .int φ.toNE ψ.toNE := rfl
@[simp] theorem toNE_all {n : ℕ} (φ : NIFormula L α (n + 1)) :
    (all φ).toNE = .all φ.toNE := rfl
@[simp] theorem toNE_ex {n : ℕ} (φ : NIFormula L α (n + 1)) :
    (ex φ).toNE = .ex .int φ.toNE := rfl
@[simp] theorem toNE_neg {n : ℕ} (φ : NIFormula L α n) : φ.neg.toNE = φ.toNE.neg := rfl

/-- The embedding `toNE` commutes with bound-variable substitution. -/
theorem toNE_substBound {n m : ℕ} (φ : NIFormula L α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).toNE = φ.toNE.substBound σ := by
  induction φ generalizing m with
  | atom | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]

/-- The embedding `toNE` commutes with `weakenLast`. -/
theorem toNE_weakenLast {n : ℕ} (φ : NIFormula L α n) :
    φ.weakenLast.toNE = φ.toNE.weakenLast := by
  simp only [weakenLast_def, NEFormula.weakenLast_def, toNE_substBound]

/-- The embedding `toNE` commutes with `substLast`. -/
theorem toNE_substLast {n : ℕ} (φ : NIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substLast t).toNE = φ.toNE.substLast t := by
  simp only [substLast_def, NEFormula.substLast_def, toNE_substBound]

end NIFormula

end Papers.arxiv_2605_02450
