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

public import Papers.arxiv_2605_02450.FirstOrderSyntax

/-!
# Ecumenical Syntax and Translations for ECI and NEK

Locally nameless first-order syntax and syntactic translations for Barroso-Nascimento's
generalist ecumenical system `ECI` (`ECIFormula`) and Krauss-style ecumenical system `NEK`
(`NEKFormula`), together with embeddings from `NIFormula` and `NEFormula`, Barroso-Nascimento's
`tECI` translation, the `tNEK` and `tNEKFull` translations from `ECIFormula` to `NEKFormula`, and
the reverse translation `sECI` from `NEKFormula` to `ECIFormula`.

## Main declarations

- `Papers.arxiv_2605_02450.ECIFormula`: first-order formulas for `ECI` with `.classical`,
  `neg`, `IsIntuitionistic`, `IsAllFree`, substitution/lifting APIs, `tECI`, `tNEK`, `tNEKFull`.
- `Papers.arxiv_2605_02450.NEKFormula`: first-order formulas for `NEK` with mode-indexed
  operators (neutral `⊥`), `neg`, substitution/lifting APIs, and `sECI`.
- `Papers.arxiv_2605_02450.NIFormula.toECI`, `toNEKInt`, `toNEKClass`, and
  `Papers.arxiv_2605_02450.NEFormula.toNEK`: canonical embeddings into `ECIFormula`/`NEKFormula`.

## Source correspondence

- `arXiv:2605.02450v1` Section 3: $\mathsf{ECI}$ syntax (`ECIFormula`), $c$-free fragment
  (`ECIFormula.IsIntuitionistic`), and translation $t\mathsf{ECI}$ (`ECIFormula.tECI`).
- `arXiv:2605.02450v1` Section 4: $\mathsf{NE}_{\mathsf{K}}$ syntax (`NEKFormula`) with
  mode-indexed $\land_c, \forall_c$ and neutral $\bot, \neg$.
- `arXiv:2605.02450v1` Section 5: $\forall$-free fragment (`ECIFormula.IsAllFree`) and
  $t\mathsf{NE}_{\mathsf{K}}$ (`ECIFormula.tNEK`).
- `arXiv:2605.02450v1` Section 6: full-language contrast (`ECIFormula.tNEKFull`,
  `NEKFormula.sECI`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02450

open FirstOrder Language

universe u v w w'

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}

section SubstHelpers

private theorem term_subst_var (t : L.Term α) : t.subst Term.var = t := by
  induction t with | var => rfl | func _ _ ih => simp [ih]

private theorem term_subst_var_sum {n : ℕ} (t : L.Term (α ⊕ Fin n)) :
    t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i ↦ &i) = t := by
  induction t with | var x => cases x <;> rfl | func _ _ ih => simp only [Term.subst, ih]

private theorem term_subst_subst {γ : Type*} (t : L.Term α) (f : α → L.Term β)
    (g : β → L.Term γ) : (t.subst f).subst g = t.subst (fun a ↦ (f a).subst g) := by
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
  rw [term_subst_relabel, show Sum.elim (Term.var ∘ Sum.inl) (Fin.snoc (fun j ↦ &j) t) ∘
    Sum.map id Fin.castSucc = (Term.var : α ⊕ Fin m → L.Term (α ⊕ Fin m)) from
    funext fun x ↦ by cases x <;> simp, term_subst_var]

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

/-- First-order formulas of the generalist ecumenical system `ECI`, extending intuitionistic
syntax with a formula-level classical marker `.classical`. -/
inductive ECIFormula (L : Language.{u, v}) (α : Type w) : ℕ → Type (max u v w)
  | atom {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) : ECIFormula L α n
  | bot {n : ℕ} : ECIFormula L α n
  | and {n : ℕ} (φ ψ : ECIFormula L α n) : ECIFormula L α n
  | or {n : ℕ} (φ ψ : ECIFormula L α n) : ECIFormula L α n
  | imp {n : ℕ} (φ ψ : ECIFormula L α n) : ECIFormula L α n
  | all {n : ℕ} (φ : ECIFormula L α (n + 1)) : ECIFormula L α n
  | ex {n : ℕ} (φ : ECIFormula L α (n + 1)) : ECIFormula L α n
  | classical {n : ℕ} (φ : ECIFormula L α n) : ECIFormula L α n

namespace ECIFormula

instance {n : ℕ} : Inhabited (ECIFormula L α n) := ⟨.bot⟩

/-- Negation `¬φ` on `ECIFormula`, defined as `φ → ⊥`. -/
def neg {n : ℕ} (φ : ECIFormula L α n) : ECIFormula L α n := φ.imp .bot

/-- Definitional unfolding lemma for `ECIFormula.neg`. -/
theorem neg_def {n : ℕ} (φ : ECIFormula L α n) : φ.neg = φ.imp .bot := rfl

/-- Negation on `ECIFormula` is injective. -/
@[simp] theorem neg_inj {n} {φ ψ : ECIFormula L α n} : φ.neg = ψ.neg ↔ φ = ψ := by simp [neg_def]

/-- Holds when an `ECIFormula` contains no classical marker `.classical` (`c`-free). -/
def IsIntuitionistic : ∀ {n : ℕ}, ECIFormula L α n → Prop
  | _, .atom _ _ | _, .bot => True
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => φ.IsIntuitionistic ∧ ψ.IsIntuitionistic
  | _, .all φ | _, .ex φ => φ.IsIntuitionistic
  | _, .classical _ => False

section
variable {n : ℕ} (φ ψ : ECIFormula L α n)
@[simp] theorem isIntuitionistic_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts : ECIFormula L α n).IsIntuitionistic := trivial
@[simp] theorem isIntuitionistic_bot : (bot : ECIFormula L α n).IsIntuitionistic := trivial
@[simp] theorem isIntuitionistic_and :
    (φ.and ψ).IsIntuitionistic ↔ φ.IsIntuitionistic ∧ ψ.IsIntuitionistic := Iff.rfl
@[simp] theorem isIntuitionistic_or :
    (φ.or ψ).IsIntuitionistic ↔ φ.IsIntuitionistic ∧ ψ.IsIntuitionistic := Iff.rfl
@[simp] theorem isIntuitionistic_imp :
    (φ.imp ψ).IsIntuitionistic ↔ φ.IsIntuitionistic ∧ ψ.IsIntuitionistic := Iff.rfl
@[simp] theorem isIntuitionistic_classical : φ.classical.IsIntuitionistic ↔ False := Iff.rfl
@[simp] theorem isIntuitionistic_neg : φ.neg.IsIntuitionistic ↔ φ.IsIntuitionistic := by
  simp [neg_def]
end
@[simp] theorem isIntuitionistic_all {n} (φ : ECIFormula L α (n + 1)) :
    (all φ).IsIntuitionistic ↔ φ.IsIntuitionistic := Iff.rfl
@[simp] theorem isIntuitionistic_ex {n} (φ : ECIFormula L α (n + 1)) :
    (ex φ).IsIntuitionistic ↔ φ.IsIntuitionistic := Iff.rfl

/-- Holds when an `ECIFormula` contains no universal quantifiers (`all`). -/
def IsAllFree : ∀ {n : ℕ}, ECIFormula L α n → Prop
  | _, .atom _ _ | _, .bot => True
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => φ.IsAllFree ∧ ψ.IsAllFree
  | _, .all _ => False
  | _, .ex φ | _, .classical φ => φ.IsAllFree

section
variable {n : ℕ} (φ ψ : ECIFormula L α n)
@[simp] theorem isAllFree_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts : ECIFormula L α n).IsAllFree := trivial
@[simp] theorem isAllFree_bot : (bot : ECIFormula L α n).IsAllFree := trivial
@[simp] theorem isAllFree_and : (φ.and ψ).IsAllFree ↔ φ.IsAllFree ∧ ψ.IsAllFree := Iff.rfl
@[simp] theorem isAllFree_or : (φ.or ψ).IsAllFree ↔ φ.IsAllFree ∧ ψ.IsAllFree := Iff.rfl
@[simp] theorem isAllFree_imp : (φ.imp ψ).IsAllFree ↔ φ.IsAllFree ∧ ψ.IsAllFree := Iff.rfl
@[simp] theorem isAllFree_classical : φ.classical.IsAllFree ↔ φ.IsAllFree := Iff.rfl
@[simp] theorem isAllFree_neg : φ.neg.IsAllFree ↔ φ.IsAllFree := by simp [neg_def]
end
@[simp] theorem isAllFree_all {n} (φ : ECIFormula L α (n + 1)) : (all φ).IsAllFree ↔ False :=
  Iff.rfl
@[simp] theorem isAllFree_ex {n} (φ : ECIFormula L α (n + 1)) : (ex φ).IsAllFree ↔ φ.IsAllFree :=
  Iff.rfl

/-- Simultaneous substitution for the `n` bound variables of an `ECIFormula`. -/
def substBound {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)) (φ : ECIFormula L α n) :
    ECIFormula L α m :=
  match φ with
  | .atom R ts => .atom R fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)
  | .bot => .bot
  | .and φ ψ => .and (φ.substBound σ) (ψ.substBound σ)
  | .or φ ψ => .or (φ.substBound σ) (ψ.substBound σ)
  | .imp φ ψ => .imp (φ.substBound σ) (ψ.substBound σ)
  | .all φ => .all (φ.substBound (liftSubst σ))
  | .ex φ => .ex (φ.substBound (liftSubst σ))
  | .classical φ => .classical (φ.substBound σ)

section
variable {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
@[simp] theorem substBound_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts).substBound σ =
      atom R fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ) := rfl
@[simp] theorem substBound_bot : (bot : ECIFormula L α n).substBound σ = bot := rfl
@[simp] theorem substBound_and (φ ψ : ECIFormula L α n) :
    (φ.and ψ).substBound σ = (φ.substBound σ).and (ψ.substBound σ) := rfl
@[simp] theorem substBound_or (φ ψ : ECIFormula L α n) :
    (φ.or ψ).substBound σ = (φ.substBound σ).or (ψ.substBound σ) := rfl
@[simp] theorem substBound_imp (φ ψ : ECIFormula L α n) :
    (φ.imp ψ).substBound σ = (φ.substBound σ).imp (ψ.substBound σ) := rfl
@[simp] theorem substBound_all (φ : ECIFormula L α (n + 1)) :
    (all φ).substBound σ = all (φ.substBound (liftSubst σ)) := rfl
@[simp] theorem substBound_ex (φ : ECIFormula L α (n + 1)) :
    (ex φ).substBound σ = ex (φ.substBound (liftSubst σ)) := rfl
@[simp] theorem substBound_classical (φ : ECIFormula L α n) :
    φ.classical.substBound σ = (φ.substBound σ).classical := rfl
@[simp] theorem substBound_neg (φ : ECIFormula L α n) :
    φ.neg.substBound σ = (φ.substBound σ).neg := rfl
end

/-- Substituting each bound variable by itself leaves an `ECIFormula` unchanged. -/
theorem substBound_id {n : ℕ} (φ : ECIFormula L α n) : φ.substBound (fun i ↦ &i) = φ := by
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
  | classical _ ih => simp only [substBound_classical, ih]

/-- Two consecutive bound-variable substitutions compose into a single `substBound`. -/
theorem substBound_substBound {n m k : ℕ} (φ : ECIFormula L α n)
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
  | classical _ ih => simp [ih]

@[simp] theorem isAllFree_substBound {n m} (φ : ECIFormula L α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).IsAllFree ↔ φ.IsAllFree := by
  induction φ generalizing m with
  | atom | bot | all => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ ih | classical _ ih => simp [ih]

/-- Shifts an `ECIFormula` into a context with one fresh outermost bound variable. -/
def weakenLast {n : ℕ} (φ : ECIFormula L α n) : ECIFormula L α (n + 1) :=
  φ.substBound (fun i ↦ &(Fin.castSucc i))

/-- Definitional unfolding lemma for `ECIFormula.weakenLast`. -/
theorem weakenLast_def {n : ℕ} (φ : ECIFormula L α n) :
    φ.weakenLast = φ.substBound (fun i ↦ &(Fin.castSucc i)) := rfl

/-- Instantiates the outermost bound variable `Fin.last n` of an `ECIFormula` with `t`. -/
def substLast {n : ℕ} (φ : ECIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) : ECIFormula L α n :=
  φ.substBound (Fin.snoc (fun i ↦ &i) t)

/-- Definitional unfolding lemma for `ECIFormula.substLast`. -/
theorem substLast_def {n : ℕ} (φ : ECIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    φ.substLast t = φ.substBound (Fin.snoc (fun i ↦ &i) t) := rfl

/-- Inserts a fresh bound variable immediately below `Fin.last n`. -/
def liftLast {n : ℕ} (φ : ECIFormula L α (n + 1)) : ECIFormula L α (n + 2) :=
  φ.substBound (liftSubst (fun i ↦ &(Fin.castSucc i)))

/-- Definitional unfolding lemma for `ECIFormula.liftLast`. -/
theorem liftLast_def {n : ℕ} (φ : ECIFormula L α (n + 1)) :
    φ.liftLast = φ.substBound (liftSubst (fun i ↦ &(Fin.castSucc i))) := rfl

section
variable {n : ℕ} (φ ψ : ECIFormula L α n)
@[simp] theorem weakenLast_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts).weakenLast = atom R fun i ↦ (ts i).relabel (Sum.map id Fin.castSucc) := by
  simp [weakenLast_def, term_subst_castSucc]
@[simp] theorem weakenLast_bot : (bot : ECIFormula L α n).weakenLast = bot := rfl
@[simp] theorem weakenLast_and : (φ.and ψ).weakenLast = φ.weakenLast.and ψ.weakenLast := rfl
@[simp] theorem weakenLast_or : (φ.or ψ).weakenLast = φ.weakenLast.or ψ.weakenLast := rfl
@[simp] theorem weakenLast_imp : (φ.imp ψ).weakenLast = φ.weakenLast.imp ψ.weakenLast := rfl
@[simp] theorem weakenLast_neg : φ.neg.weakenLast = φ.weakenLast.neg := rfl
@[simp] theorem weakenLast_classical : φ.classical.weakenLast = φ.weakenLast.classical := rfl
@[simp] theorem isAllFree_weakenLast : φ.weakenLast.IsAllFree ↔ φ.IsAllFree :=
  isAllFree_substBound ..
end
@[simp] theorem weakenLast_all {n} (φ : ECIFormula L α (n + 1)) :
    (all φ).weakenLast = all φ.liftLast := rfl
@[simp] theorem weakenLast_ex {n} (φ : ECIFormula L α (n + 1)) :
    (ex φ).weakenLast = ex φ.liftLast := rfl

section
variable {n : ℕ} (φ ψ : ECIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n))
@[simp] theorem substLast_bot : (bot : ECIFormula L α (n + 1)).substLast t = bot := rfl
@[simp] theorem substLast_and : (φ.and ψ).substLast t = (φ.substLast t).and (ψ.substLast t) := rfl
@[simp] theorem substLast_or : (φ.or ψ).substLast t = (φ.substLast t).or (ψ.substLast t) := rfl
@[simp] theorem substLast_imp : (φ.imp ψ).substLast t = (φ.substLast t).imp (ψ.substLast t) := rfl
@[simp] theorem substLast_neg : φ.neg.substLast t = (φ.substLast t).neg := rfl
@[simp] theorem substLast_classical : φ.classical.substLast t = (φ.substLast t).classical := rfl
@[simp] theorem isAllFree_substLast : (φ.substLast t).IsAllFree ↔ φ.IsAllFree :=
  isAllFree_substBound ..
end
@[simp] theorem substLast_all {n} (φ : ECIFormula L α (n + 2)) (t : L.Term (α ⊕ Fin n)) :
    (all φ).substLast t = all (φ.substBound (liftSubst (Fin.snoc (fun i ↦ &i) t))) := rfl
@[simp] theorem substLast_ex {n} (φ : ECIFormula L α (n + 2)) (t : L.Term (α ⊕ Fin n)) :
    (ex φ).substLast t = ex (φ.substBound (liftSubst (Fin.snoc (fun i ↦ &i) t))) := rfl

/-- Substituting into a freshly weakened `ECIFormula` cancels the weakening. -/
@[simp] theorem substLast_weakenLast {n : ℕ} (φ : ECIFormula L α n) (t : L.Term (α ⊕ Fin n)) :
    φ.weakenLast.substLast t = φ := by
  simp only [weakenLast_def, substLast_def, substBound_substBound]; convert φ.substBound_id; simp

private theorem substLast_liftSubst {n m : ℕ} (φ : ECIFormula L α (n + 1))
    (σ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin m)) :
    (φ.substBound (liftSubst σ)).substLast t = φ.substBound (Fin.snoc σ t) := by
  simp only [substLast_def, substBound_substBound]; congr 1; funext j
  cases j using Fin.lastCases with
  | cast i => simp only [liftSubst_castSucc, term_subst_snoc_castSucc, Fin.snoc_castSucc]
  | last => simp

/-- Substituting `&(Fin.last n)` for the outermost variable after `liftLast` yields `φ`. -/
theorem substLast_liftLast_last {n : ℕ} (φ : ECIFormula L α (n + 1)) :
    φ.liftLast.substLast (&(Fin.last n)) = φ := by
  rw [liftLast_def, substLast_liftSubst]
  refine (congrArg (fun τ ↦ φ.substBound τ) ?_).trans φ.substBound_id
  funext j; cases j using Fin.lastCases <;> simp

/-- `substLast` commutes with `substBound` via `liftSubst`. -/
theorem substLast_substBound {n m : ℕ} (φ : ECIFormula L α (n + 1))
    (σ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substBound (liftSubst σ)).substLast (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) =
      (φ.substLast t).substBound σ := by
  rw [substLast_liftSubst, substLast_def, substBound_substBound]
  congr 1; funext j; cases j using Fin.lastCases <;> simp

/-- `weakenLast` commutes with `substBound` via `liftSubst`. -/
theorem weakenLast_substBound {n m : ℕ} (φ : ECIFormula L α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).weakenLast = φ.weakenLast.substBound (liftSubst σ) := by
  simp only [weakenLast_def, substBound_substBound]; congr 1; funext i; simp [term_subst_castSucc]

/-- Relabels the free variables of an `ECIFormula` along `f : α → β`. -/
def relabelFree (f : α → β) {n : ℕ} (φ : ECIFormula L α n) : ECIFormula L β n :=
  match φ with
  | .atom R ts => .atom R fun i ↦ (ts i).relabel (Sum.map f id)
  | .bot => .bot
  | .and φ ψ => .and (φ.relabelFree f) (ψ.relabelFree f)
  | .or φ ψ => .or (φ.relabelFree f) (ψ.relabelFree f)
  | .imp φ ψ => .imp (φ.relabelFree f) (ψ.relabelFree f)
  | .all φ => .all (φ.relabelFree f)
  | .ex φ => .ex (φ.relabelFree f)
  | .classical φ => .classical (φ.relabelFree f)

section
variable {n : ℕ} (f : α → β) (φ ψ : ECIFormula L α n)
@[simp] theorem relabelFree_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts).relabelFree f = atom R fun i ↦ (ts i).relabel (Sum.map f id) := rfl
@[simp] theorem relabelFree_bot : (bot : ECIFormula L α n).relabelFree f = bot := rfl
@[simp] theorem relabelFree_and :
    (φ.and ψ).relabelFree f = (φ.relabelFree f).and (ψ.relabelFree f) := rfl
@[simp] theorem relabelFree_or :
    (φ.or ψ).relabelFree f = (φ.relabelFree f).or (ψ.relabelFree f) := rfl
@[simp] theorem relabelFree_imp :
    (φ.imp ψ).relabelFree f = (φ.relabelFree f).imp (ψ.relabelFree f) := rfl
@[simp] theorem relabelFree_classical :
    φ.classical.relabelFree f = (φ.relabelFree f).classical := rfl
@[simp] theorem relabelFree_neg : φ.neg.relabelFree f = (φ.relabelFree f).neg := rfl
end
@[simp] theorem relabelFree_all {n} (f : α → β) (φ : ECIFormula L α (n + 1)) :
    (all φ).relabelFree f = all (φ.relabelFree f) := rfl
@[simp] theorem relabelFree_ex {n} (f : α → β) (φ : ECIFormula L α (n + 1)) :
    (ex φ).relabelFree f = ex (φ.relabelFree f) := rfl

/-- Barroso-Nascimento's recursive translation `tECI` from `ECIFormula` to `NIFormula`,
replacing each `.classical` wrapper by double negation. -/
def tECI : ∀ {n : ℕ}, ECIFormula L α n → NIFormula L α n
  | _, .atom R ts => .atom R ts
  | _, .bot => .bot
  | _, .and φ ψ => .and φ.tECI ψ.tECI
  | _, .or φ ψ => .or φ.tECI ψ.tECI
  | _, .imp φ ψ => .imp φ.tECI ψ.tECI
  | _, .all φ => .all φ.tECI
  | _, .ex φ => .ex φ.tECI
  | _, .classical φ => φ.tECI.neg.neg

section
variable {n : ℕ} (φ ψ : ECIFormula L α n)
@[simp] theorem tECI_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts : ECIFormula L α n).tECI = .atom R ts := rfl
@[simp] theorem tECI_bot : (bot : ECIFormula L α n).tECI = .bot := rfl
@[simp] theorem tECI_and : (φ.and ψ).tECI = .and φ.tECI ψ.tECI := rfl
@[simp] theorem tECI_or : (φ.or ψ).tECI = .or φ.tECI ψ.tECI := rfl
@[simp] theorem tECI_imp : (φ.imp ψ).tECI = .imp φ.tECI ψ.tECI := rfl
@[simp] theorem tECI_classical : φ.classical.tECI = φ.tECI.neg.neg := rfl
@[simp] theorem tECI_neg : φ.neg.tECI = φ.tECI.neg := by
  simp only [neg_def, NIFormula.neg_def, tECI_imp, tECI_bot]
end
@[simp] theorem tECI_all {n} (φ : ECIFormula L α (n + 1)) : (all φ).tECI = .all φ.tECI := rfl
@[simp] theorem tECI_ex {n} (φ : ECIFormula L α (n + 1)) : (ex φ).tECI = .ex φ.tECI := rfl

/-- The translation `tECI` commutes with bound-variable substitution. -/
theorem tECI_substBound {n m : ℕ} (φ : ECIFormula L α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).tECI = φ.tECI.substBound σ := by
  induction φ generalizing m with
  | atom | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih | classical _ ih => simp [ih]

/-- The translation `tECI` commutes with `weakenLast`. -/
theorem tECI_weakenLast {n : ℕ} (φ : ECIFormula L α n) : φ.weakenLast.tECI = φ.tECI.weakenLast := by
  simp only [weakenLast_def, NIFormula.weakenLast_def, tECI_substBound]

/-- The translation `tECI` commutes with `substLast`. -/
theorem tECI_substLast {n : ℕ} (φ : ECIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substLast t).tECI = φ.tECI.substLast t := by
  simp only [substLast_def, NIFormula.substLast_def, tECI_substBound]

end ECIFormula

/-- First-order formulas of the Krauss-style ecumenical system `NEK` with neutral `⊥` and
mode-indexed atomic predicates, `∧`, `∨`, `→`, `∀`, and `∃`. -/
inductive NEKFormula (L : Language.{u, v}) (α : Type w) : ℕ → Type (max u v w)
  | atom {n l : ℕ} (m : Mode) (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      NEKFormula L α n
  | bot {n : ℕ} : NEKFormula L α n
  | and {n : ℕ} (m : Mode) (φ ψ : NEKFormula L α n) : NEKFormula L α n
  | or {n : ℕ} (m : Mode) (φ ψ : NEKFormula L α n) : NEKFormula L α n
  | imp {n : ℕ} (m : Mode) (φ ψ : NEKFormula L α n) : NEKFormula L α n
  | all {n : ℕ} (m : Mode) (φ : NEKFormula L α (n + 1)) : NEKFormula L α n
  | ex {n : ℕ} (m : Mode) (φ : NEKFormula L α (n + 1)) : NEKFormula L α n

namespace NEKFormula

instance {n : ℕ} : Inhabited (NEKFormula L α n) := ⟨.bot⟩

/-- Neutral negation `¬φ` on `NEKFormula`, defined via intuitionistic implication as `φ →_i ⊥`. -/
def neg {n : ℕ} (φ : NEKFormula L α n) : NEKFormula L α n := φ.imp .int .bot

/-- Definitional unfolding lemma for `NEKFormula.neg`. -/
theorem neg_def {n : ℕ} (φ : NEKFormula L α n) : φ.neg = φ.imp .int .bot := rfl

/-- Negation on `NEKFormula` is injective. -/
@[simp] theorem neg_inj {n} {φ ψ : NEKFormula L α n} : φ.neg = ψ.neg ↔ φ = ψ := by simp [neg_def]

/-- Simultaneous substitution for the `n` bound variables of an `NEKFormula`. -/
def substBound {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)) (φ : NEKFormula L α n) :
    NEKFormula L α m :=
  match φ with
  | .atom md R ts => .atom md R fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)
  | .bot => .bot
  | .and md φ ψ => .and md (φ.substBound σ) (ψ.substBound σ)
  | .or md φ ψ => .or md (φ.substBound σ) (ψ.substBound σ)
  | .imp md φ ψ => .imp md (φ.substBound σ) (ψ.substBound σ)
  | .all md φ => .all md (φ.substBound (liftSubst σ))
  | .ex md φ => .ex md (φ.substBound (liftSubst σ))

section
variable {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m))
@[simp] theorem substBound_atom {l} (md : Mode) (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : (atom md R ts).substBound σ =
      atom md R fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ) := rfl
@[simp] theorem substBound_bot : (bot : NEKFormula L α n).substBound σ = bot := rfl
@[simp] theorem substBound_and (md : Mode) (φ ψ : NEKFormula L α n) :
    (and md φ ψ).substBound σ = and md (φ.substBound σ) (ψ.substBound σ) := rfl
@[simp] theorem substBound_or (md : Mode) (φ ψ : NEKFormula L α n) :
    (or md φ ψ).substBound σ = or md (φ.substBound σ) (ψ.substBound σ) := rfl
@[simp] theorem substBound_imp (md : Mode) (φ ψ : NEKFormula L α n) :
    (imp md φ ψ).substBound σ = imp md (φ.substBound σ) (ψ.substBound σ) := rfl
@[simp] theorem substBound_all (md : Mode) (φ : NEKFormula L α (n + 1)) :
    (all md φ).substBound σ = all md (φ.substBound (liftSubst σ)) := rfl
@[simp] theorem substBound_ex (md : Mode) (φ : NEKFormula L α (n + 1)) :
    (ex md φ).substBound σ = ex md (φ.substBound (liftSubst σ)) := rfl
@[simp] theorem substBound_neg (φ : NEKFormula L α n) :
    φ.neg.substBound σ = (φ.substBound σ).neg := rfl
end

/-- Substituting each bound variable by itself leaves an `NEKFormula` unchanged. -/
theorem substBound_id {n : ℕ} (φ : NEKFormula L α n) : φ.substBound (fun i ↦ &i) = φ := by
  induction φ with
  | atom _ R ts =>
    simp only [substBound_atom]
    exact congrArg (atom _ R) (funext fun i ↦ term_subst_var_sum (ts i))
  | bot => rfl
  | and _ _ _ ih₁ ih₂ => simp only [substBound_and, ih₁, ih₂]
  | or _ _ _ ih₁ ih₂ => simp only [substBound_or, ih₁, ih₂]
  | imp _ _ _ ih₁ ih₂ => simp only [substBound_imp, ih₁, ih₂]
  | all _ _ ih => simp only [substBound_all, liftSubst_var, ih]
  | ex _ _ ih => simp only [substBound_ex, liftSubst_var, ih]

/-- Two consecutive bound-variable substitutions compose into a single `substBound`. -/
theorem substBound_substBound {n m k : ℕ} (φ : NEKFormula L α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) (τ : Fin m → L.Term (α ⊕ Fin k)) :
    (φ.substBound σ).substBound τ =
      φ.substBound (fun i ↦ (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) := by
  induction φ generalizing m k with
  | atom _ R ts =>
    simp only [substBound_atom, term_subst_subst]
    congr 1; funext i; congr 1; funext x; cases x <;> rfl
  | bot => rfl
  | and _ _ _ ih₁ ih₂ | or _ _ _ ih₁ ih₂ | imp _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih | ex _ _ ih => simp [ih, liftSubst_subst_comp]

/-- Shifts an `NEKFormula` into a context with one fresh outermost bound variable. -/
def weakenLast {n : ℕ} (φ : NEKFormula L α n) : NEKFormula L α (n + 1) :=
  φ.substBound (fun i ↦ &(Fin.castSucc i))

/-- Definitional unfolding lemma for `NEKFormula.weakenLast`. -/
theorem weakenLast_def {n : ℕ} (φ : NEKFormula L α n) :
    φ.weakenLast = φ.substBound (fun i ↦ &(Fin.castSucc i)) := rfl

/-- Instantiates the outermost bound variable `Fin.last n` of an `NEKFormula` with `t`. -/
def substLast {n : ℕ} (φ : NEKFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) : NEKFormula L α n :=
  φ.substBound (Fin.snoc (fun i ↦ &i) t)

/-- Definitional unfolding lemma for `NEKFormula.substLast`. -/
theorem substLast_def {n : ℕ} (φ : NEKFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    φ.substLast t = φ.substBound (Fin.snoc (fun i ↦ &i) t) := rfl

/-- Inserts a fresh bound variable immediately below `Fin.last n`. -/
def liftLast {n : ℕ} (φ : NEKFormula L α (n + 1)) : NEKFormula L α (n + 2) :=
  φ.substBound (liftSubst (fun i ↦ &(Fin.castSucc i)))

/-- Definitional unfolding lemma for `NEKFormula.liftLast`. -/
theorem liftLast_def {n : ℕ} (φ : NEKFormula L α (n + 1)) :
    φ.liftLast = φ.substBound (liftSubst (fun i ↦ &(Fin.castSucc i))) := rfl

section
variable {n : ℕ} (md : Mode) (φ ψ : NEKFormula L α n)
@[simp] theorem weakenLast_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom md R ts).weakenLast =
      atom md R fun i ↦ (ts i).relabel (Sum.map id Fin.castSucc) := by
  simp [weakenLast_def, term_subst_castSucc]
@[simp] theorem weakenLast_bot : (bot : NEKFormula L α n).weakenLast = bot := rfl
@[simp] theorem weakenLast_and : (and md φ ψ).weakenLast = and md φ.weakenLast ψ.weakenLast := rfl
@[simp] theorem weakenLast_or : (or md φ ψ).weakenLast = or md φ.weakenLast ψ.weakenLast := rfl
@[simp] theorem weakenLast_imp : (imp md φ ψ).weakenLast = imp md φ.weakenLast ψ.weakenLast := rfl
end
@[simp] theorem weakenLast_neg {n} (φ : NEKFormula L α n) : φ.neg.weakenLast = φ.weakenLast.neg :=
  rfl
@[simp] theorem weakenLast_all {n} (md : Mode) (φ : NEKFormula L α (n + 1)) :
    (all md φ).weakenLast = all md φ.liftLast := rfl
@[simp] theorem weakenLast_ex {n} (md : Mode) (φ : NEKFormula L α (n + 1)) :
    (ex md φ).weakenLast = ex md φ.liftLast := rfl

section
variable {n : ℕ} (md : Mode) (φ ψ : NEKFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n))
@[simp] theorem substLast_and :
    (and md φ ψ).substLast t = and md (φ.substLast t) (ψ.substLast t) := rfl
@[simp] theorem substLast_or : (or md φ ψ).substLast t = or md (φ.substLast t) (ψ.substLast t) :=
  rfl
@[simp] theorem substLast_imp :
    (imp md φ ψ).substLast t = imp md (φ.substLast t) (ψ.substLast t) := rfl
end
@[simp] theorem substLast_bot {n} (t : L.Term (α ⊕ Fin n)) :
    (bot : NEKFormula L α (n + 1)).substLast t = bot := rfl
@[simp] theorem substLast_neg {n} (φ : NEKFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    φ.neg.substLast t = (φ.substLast t).neg := rfl
@[simp] theorem substLast_all {n} (md : Mode) (φ : NEKFormula L α (n + 2))
    (t : L.Term (α ⊕ Fin n)) :
    (all md φ).substLast t = all md (φ.substBound (liftSubst (Fin.snoc (fun i ↦ &i) t))) := rfl
@[simp] theorem substLast_ex {n} (md : Mode) (φ : NEKFormula L α (n + 2))
    (t : L.Term (α ⊕ Fin n)) :
    (ex md φ).substLast t = ex md (φ.substBound (liftSubst (Fin.snoc (fun i ↦ &i) t))) := rfl

/-- Substituting into a freshly weakened `NEKFormula` cancels the weakening. -/
@[simp] theorem substLast_weakenLast {n : ℕ} (φ : NEKFormula L α n) (t : L.Term (α ⊕ Fin n)) :
    φ.weakenLast.substLast t = φ := by
  simp only [weakenLast_def, substLast_def, substBound_substBound]; convert φ.substBound_id; simp

private theorem substLast_liftSubst {n m : ℕ} (φ : NEKFormula L α (n + 1))
    (σ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin m)) :
    (φ.substBound (liftSubst σ)).substLast t = φ.substBound (Fin.snoc σ t) := by
  simp only [substLast_def, substBound_substBound]; congr 1; funext j
  cases j using Fin.lastCases with
  | cast i => simp only [liftSubst_castSucc, term_subst_snoc_castSucc, Fin.snoc_castSucc]
  | last => simp

/-- Substituting `&(Fin.last n)` for the outermost variable after `liftLast` yields `φ`. -/
theorem substLast_liftLast_last {n : ℕ} (φ : NEKFormula L α (n + 1)) :
    φ.liftLast.substLast (&(Fin.last n)) = φ := by
  rw [liftLast_def, substLast_liftSubst]
  refine (congrArg (fun τ ↦ φ.substBound τ) ?_).trans φ.substBound_id
  funext j; cases j using Fin.lastCases <;> simp

/-- `substLast` commutes with `substBound` via `liftSubst`. -/
theorem substLast_substBound {n m : ℕ} (φ : NEKFormula L α (n + 1))
    (σ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substBound (liftSubst σ)).substLast (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) =
      (φ.substLast t).substBound σ := by
  rw [substLast_liftSubst, substLast_def, substBound_substBound]
  congr 1; funext j; cases j using Fin.lastCases <;> simp

/-- `weakenLast` commutes with `substBound` via `liftSubst`. -/
theorem weakenLast_substBound {n m : ℕ} (φ : NEKFormula L α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).weakenLast = φ.weakenLast.substBound (liftSubst σ) := by
  simp only [weakenLast_def, substBound_substBound]; congr 1; funext i; simp [term_subst_castSucc]

/-- Relabels the free variables of an `NEKFormula` along `f : α → β`. -/
def relabelFree (f : α → β) {n : ℕ} (φ : NEKFormula L α n) : NEKFormula L β n :=
  match φ with
  | .atom md R ts => .atom md R fun i ↦ (ts i).relabel (Sum.map f id)
  | .bot => .bot
  | .and md φ ψ => .and md (φ.relabelFree f) (ψ.relabelFree f)
  | .or md φ ψ => .or md (φ.relabelFree f) (ψ.relabelFree f)
  | .imp md φ ψ => .imp md (φ.relabelFree f) (ψ.relabelFree f)
  | .all md φ => .all md (φ.relabelFree f)
  | .ex md φ => .ex md (φ.relabelFree f)

section
variable {n : ℕ} (f : α → β) (md : Mode) (φ ψ : NEKFormula L α n)
@[simp] theorem relabelFree_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom md R ts).relabelFree f = atom md R fun i ↦ (ts i).relabel (Sum.map f id) := rfl
@[simp] theorem relabelFree_bot : (bot : NEKFormula L α n).relabelFree f = bot := rfl
@[simp] theorem relabelFree_and :
    (and md φ ψ).relabelFree f = and md (φ.relabelFree f) (ψ.relabelFree f) := rfl
@[simp] theorem relabelFree_or :
    (or md φ ψ).relabelFree f = or md (φ.relabelFree f) (ψ.relabelFree f) := rfl
@[simp] theorem relabelFree_imp :
    (imp md φ ψ).relabelFree f = imp md (φ.relabelFree f) (ψ.relabelFree f) := rfl
end
@[simp] theorem relabelFree_all {n} (f : α → β) (md : Mode) (φ : NEKFormula L α (n + 1)) :
    (all md φ).relabelFree f = all md (φ.relabelFree f) := rfl
@[simp] theorem relabelFree_ex {n} (f : α → β) (md : Mode) (φ : NEKFormula L α (n + 1)) :
    (ex md φ).relabelFree f = ex md (φ.relabelFree f) := rfl
@[simp] theorem relabelFree_neg {n} (f : α → β) (φ : NEKFormula L α n) :
    φ.neg.relabelFree f = (φ.relabelFree f).neg := rfl

end NEKFormula

namespace NIFormula

/-- Embeds a standard first-order formula into `ECIFormula` as a `c`-free formula. -/
def toECI : ∀ {n : ℕ}, NIFormula L α n → ECIFormula L α n
  | _, .atom R ts => .atom R ts
  | _, .bot => .bot
  | _, .and φ ψ => .and φ.toECI ψ.toECI
  | _, .or φ ψ => .or φ.toECI ψ.toECI
  | _, .imp φ ψ => .imp φ.toECI ψ.toECI
  | _, .all φ => .all φ.toECI
  | _, .ex φ => .ex φ.toECI

section
variable {n : ℕ} (φ ψ : NIFormula L α n)
@[simp] theorem toECI_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts : NIFormula L α n).toECI = .atom R ts := rfl
@[simp] theorem toECI_bot : (bot : NIFormula L α n).toECI = .bot := rfl
@[simp] theorem toECI_and : (φ.and ψ).toECI = .and φ.toECI ψ.toECI := rfl
@[simp] theorem toECI_or : (φ.or ψ).toECI = .or φ.toECI ψ.toECI := rfl
@[simp] theorem toECI_imp : (φ.imp ψ).toECI = .imp φ.toECI ψ.toECI := rfl
@[simp] theorem toECI_neg : φ.neg.toECI = φ.toECI.neg := by
  simp only [NIFormula.neg_def, ECIFormula.neg_def, toECI_imp, toECI_bot]
end
@[simp] theorem toECI_all {n} (φ : NIFormula L α (n + 1)) : (all φ).toECI = .all φ.toECI := rfl
@[simp] theorem toECI_ex {n} (φ : NIFormula L α (n + 1)) : (ex φ).toECI = .ex φ.toECI := rfl

/-- `tECI` is a left inverse to `NIFormula.toECI`. -/
@[simp] theorem tECI_toECI {n : ℕ} (φ : NIFormula L α n) : φ.toECI.tECI = φ := by
  induction φ with
  | atom | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]

/-- Every formula embedded via `NIFormula.toECI` is `c`-free (`IsIntuitionistic`). -/
@[simp] theorem isIntuitionistic_toECI {n : ℕ} (φ : NIFormula L α n) :
    φ.toECI.IsIntuitionistic := by
  induction φ with
  | atom | bot => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]

/-- `NIFormula.toECI` commutes with bound-variable substitution. -/
theorem toECI_substBound {n m : ℕ} (φ : NIFormula L α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).toECI = φ.toECI.substBound σ := by
  induction φ generalizing m with
  | atom | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]

/-- `NIFormula.toECI` commutes with `weakenLast`. -/
theorem toECI_weakenLast {n : ℕ} (φ : NIFormula L α n) : φ.weakenLast.toECI = φ.toECI.weakenLast :=
  by simp only [NIFormula.weakenLast_def, ECIFormula.weakenLast_def, toECI_substBound]

/-- `NIFormula.toECI` commutes with `substLast`. -/
theorem toECI_substLast {n : ℕ} (φ : NIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substLast t).toECI = φ.toECI.substLast t := by
  simp only [NIFormula.substLast_def, ECIFormula.substLast_def, toECI_substBound]

/-- Embeds a standard first-order formula into `NEKFormula` using intuitionistic operators. -/
def toNEKInt : ∀ {n : ℕ}, NIFormula L α n → NEKFormula L α n
  | _, .atom R ts => .atom .int R ts
  | _, .bot => .bot
  | _, .and φ ψ => .and .int φ.toNEKInt ψ.toNEKInt
  | _, .or φ ψ => .or .int φ.toNEKInt ψ.toNEKInt
  | _, .imp φ ψ => .imp .int φ.toNEKInt ψ.toNEKInt
  | _, .all φ => .all .int φ.toNEKInt
  | _, .ex φ => .ex .int φ.toNEKInt

section
variable {n : ℕ} (φ ψ : NIFormula L α n)
@[simp] theorem toNEKInt_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts : NIFormula L α n).toNEKInt = .atom .int R ts := rfl
@[simp] theorem toNEKInt_bot : (bot : NIFormula L α n).toNEKInt = .bot := rfl
@[simp] theorem toNEKInt_and : (φ.and ψ).toNEKInt = .and .int φ.toNEKInt ψ.toNEKInt := rfl
@[simp] theorem toNEKInt_or : (φ.or ψ).toNEKInt = .or .int φ.toNEKInt ψ.toNEKInt := rfl
@[simp] theorem toNEKInt_imp : (φ.imp ψ).toNEKInt = .imp .int φ.toNEKInt ψ.toNEKInt := rfl
@[simp] theorem toNEKInt_neg : φ.neg.toNEKInt = φ.toNEKInt.neg := by
  simp only [NIFormula.neg_def, NEKFormula.neg_def, toNEKInt_imp, toNEKInt_bot]
end
@[simp] theorem toNEKInt_all {n} (φ : NIFormula L α (n + 1)) :
    (all φ).toNEKInt = .all .int φ.toNEKInt := rfl
@[simp] theorem toNEKInt_ex {n} (φ : NIFormula L α (n + 1)) :
    (ex φ).toNEKInt = .ex .int φ.toNEKInt := rfl

/-- `NIFormula.toNEKInt` commutes with bound-variable substitution. -/
theorem toNEKInt_substBound {n m : ℕ} (φ : NIFormula L α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).toNEKInt = φ.toNEKInt.substBound σ := by
  induction φ generalizing m with
  | atom | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]

/-- `NIFormula.toNEKInt` commutes with `weakenLast`. -/
theorem toNEKInt_weakenLast {n : ℕ} (φ : NIFormula L α n) :
    φ.weakenLast.toNEKInt = φ.toNEKInt.weakenLast := by
  simp only [NIFormula.weakenLast_def, NEKFormula.weakenLast_def, toNEKInt_substBound]

/-- `NIFormula.toNEKInt` commutes with `substLast`. -/
theorem toNEKInt_substLast {n : ℕ} (φ : NIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substLast t).toNEKInt = φ.toNEKInt.substLast t := by
  simp only [NIFormula.substLast_def, NEKFormula.substLast_def, toNEKInt_substBound]

/-- Embeds a standard first-order formula into `NEKFormula` using classical operators. -/
def toNEKClass : ∀ {n : ℕ}, NIFormula L α n → NEKFormula L α n
  | _, .atom R ts => .atom .class R ts
  | _, .bot => .bot
  | _, .and φ ψ => .and .class φ.toNEKClass ψ.toNEKClass
  | _, .or φ ψ => .or .class φ.toNEKClass ψ.toNEKClass
  | _, .imp φ ψ => .imp .class φ.toNEKClass ψ.toNEKClass
  | _, .all φ => .all .class φ.toNEKClass
  | _, .ex φ => .ex .class φ.toNEKClass

section
variable {n : ℕ} (φ ψ : NIFormula L α n)
@[simp] theorem toNEKClass_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts : NIFormula L α n).toNEKClass = .atom .class R ts := rfl
@[simp] theorem toNEKClass_bot : (bot : NIFormula L α n).toNEKClass = .bot := rfl
@[simp] theorem toNEKClass_and : (φ.and ψ).toNEKClass = .and .class φ.toNEKClass ψ.toNEKClass :=
  rfl
@[simp] theorem toNEKClass_or : (φ.or ψ).toNEKClass = .or .class φ.toNEKClass ψ.toNEKClass := rfl
@[simp] theorem toNEKClass_imp : (φ.imp ψ).toNEKClass = .imp .class φ.toNEKClass ψ.toNEKClass :=
  rfl
@[simp] theorem toNEKClass_neg : φ.neg.toNEKClass = .imp .class φ.toNEKClass .bot := by
  simp only [NIFormula.neg_def, toNEKClass_imp, toNEKClass_bot]
end
@[simp] theorem toNEKClass_all {n} (φ : NIFormula L α (n + 1)) :
    (all φ).toNEKClass = .all .class φ.toNEKClass := rfl
@[simp] theorem toNEKClass_ex {n} (φ : NIFormula L α (n + 1)) :
    (ex φ).toNEKClass = .ex .class φ.toNEKClass := rfl

/-- `NIFormula.toNEKClass` commutes with bound-variable substitution. -/
theorem toNEKClass_substBound {n m : ℕ} (φ : NIFormula L α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).toNEKClass = φ.toNEKClass.substBound σ := by
  induction φ generalizing m with
  | atom | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]

/-- `NIFormula.toNEKClass` commutes with `weakenLast`. -/
theorem toNEKClass_weakenLast {n : ℕ} (φ : NIFormula L α n) :
    φ.weakenLast.toNEKClass = φ.toNEKClass.weakenLast := by
  simp only [NIFormula.weakenLast_def, NEKFormula.weakenLast_def, toNEKClass_substBound]

/-- `NIFormula.toNEKClass` commutes with `substLast`. -/
theorem toNEKClass_substLast {n : ℕ} (φ : NIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substLast t).toNEKClass = φ.toNEKClass.substLast t := by
  simp only [NIFormula.substLast_def, NEKFormula.substLast_def, toNEKClass_substBound]

end NIFormula

namespace NEFormula

/-- Embeds a Prawitz ecumenical formula `NEFormula` into `NEKFormula`, interpreting neutral `∧`
and `∀` by `.and .int` and `.all .int` while preserving all operator modes. -/
def toNEK : ∀ {n : ℕ}, NEFormula L α n → NEKFormula L α n
  | _, .atom md R ts => .atom md R ts
  | _, .bot => .bot
  | _, .and φ ψ => .and .int φ.toNEK ψ.toNEK
  | _, .or md φ ψ => .or md φ.toNEK ψ.toNEK
  | _, .imp md φ ψ => .imp md φ.toNEK ψ.toNEK
  | _, .all φ => .all .int φ.toNEK
  | _, .ex md φ => .ex md φ.toNEK

section
variable {n : ℕ} (md : Mode) (φ ψ : NEFormula L α n)
@[simp] theorem toNEK_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom md R ts : NEFormula L α n).toNEK = .atom md R ts := rfl
@[simp] theorem toNEK_or : (or md φ ψ).toNEK = .or md φ.toNEK ψ.toNEK := rfl
@[simp] theorem toNEK_imp : (imp md φ ψ).toNEK = .imp md φ.toNEK ψ.toNEK := rfl
end
@[simp] theorem toNEK_bot {n} : (bot : NEFormula L α n).toNEK = .bot := rfl
@[simp] theorem toNEK_and {n} (φ ψ : NEFormula L α n) :
    (φ.and ψ).toNEK = .and .int φ.toNEK ψ.toNEK := rfl
@[simp] theorem toNEK_all {n} (φ : NEFormula L α (n + 1)) : (all φ).toNEK = .all .int φ.toNEK :=
  rfl
@[simp] theorem toNEK_ex {n} (md : Mode) (φ : NEFormula L α (n + 1)) :
    (ex md φ).toNEK = .ex md φ.toNEK := rfl
@[simp] theorem toNEK_neg {n} (φ : NEFormula L α n) : φ.neg.toNEK = φ.toNEK.neg := by
  simp only [NEFormula.neg_def, NEKFormula.neg_def, toNEK_imp, toNEK_bot]

/-- `NEFormula.toNEK` commutes with bound-variable substitution. -/
theorem toNEK_substBound {n m : ℕ} (φ : NEFormula L α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).toNEK = φ.toNEK.substBound σ := by
  induction φ generalizing m with
  | atom | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ _ ih₁ ih₂ | imp _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ _ ih => simp [ih]

/-- `NEFormula.toNEK` commutes with `weakenLast`. -/
theorem toNEK_weakenLast {n : ℕ} (φ : NEFormula L α n) : φ.weakenLast.toNEK = φ.toNEK.weakenLast :=
  by simp only [NEFormula.weakenLast_def, NEKFormula.weakenLast_def, toNEK_substBound]

/-- `NEFormula.toNEK` commutes with `substLast`. -/
theorem toNEK_substLast {n : ℕ} (φ : NEFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substLast t).toNEK = φ.toNEK.substLast t := by
  simp only [NEFormula.substLast_def, NEKFormula.substLast_def, toNEK_substBound]

end NEFormula

namespace ECIFormula

/-- Structural translation `tNEK` from `ECIFormula` to `NEKFormula`, interpreting `.classical`
prefixes via classical `NEK` operators and collapsing nested `.classical` markers. -/
def tNEK : ∀ {n : ℕ}, ECIFormula L α n → NEKFormula L α n
  | _, .atom R ts => .atom .int R ts
  | _, .bot => .bot
  | _, .and φ ψ => .and .int φ.tNEK ψ.tNEK
  | _, .or φ ψ => .or .int φ.tNEK ψ.tNEK
  | _, .imp φ ψ => .imp .int φ.tNEK ψ.tNEK
  | _, .all φ => .all .int φ.tNEK
  | _, .ex φ => .ex .int φ.tNEK
  | _, .classical (.atom R ts) => .atom .class R ts
  | _, .classical .bot => .bot
  | _, .classical (.and φ ψ) => .and .class φ.tNEK ψ.tNEK
  | _, .classical (.or φ ψ) => .or .class φ.tNEK ψ.tNEK
  | _, .classical (.imp φ ψ) => .imp .class φ.tNEK ψ.tNEK
  | _, .classical (.all φ) => .all .class φ.tNEK
  | _, .classical (.ex φ) => .ex .class φ.tNEK
  | _, .classical (.classical φ) => φ.classical.tNEK

section
variable {n : ℕ} (φ ψ : ECIFormula L α n)
@[simp] theorem tNEK_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts : ECIFormula L α n).tNEK = .atom .int R ts := rfl
@[simp] theorem tNEK_bot : (bot : ECIFormula L α n).tNEK = .bot := rfl
@[simp] theorem tNEK_and : (φ.and ψ).tNEK = .and .int φ.tNEK ψ.tNEK := rfl
@[simp] theorem tNEK_or : (φ.or ψ).tNEK = .or .int φ.tNEK ψ.tNEK := rfl
@[simp] theorem tNEK_imp : (φ.imp ψ).tNEK = .imp .int φ.tNEK ψ.tNEK := rfl
@[simp] theorem tNEK_classical_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts : ECIFormula L α n).classical.tNEK = .atom .class R ts := rfl
@[simp] theorem tNEK_classical_bot : (bot : ECIFormula L α n).classical.tNEK = .bot := rfl
@[simp] theorem tNEK_classical_and : (φ.and ψ).classical.tNEK = .and .class φ.tNEK ψ.tNEK := rfl
@[simp] theorem tNEK_classical_or : (φ.or ψ).classical.tNEK = .or .class φ.tNEK ψ.tNEK := rfl
@[simp] theorem tNEK_classical_imp : (φ.imp ψ).classical.tNEK = .imp .class φ.tNEK ψ.tNEK := rfl
@[simp] theorem tNEK_classical_classical : φ.classical.classical.tNEK = φ.classical.tNEK := rfl
@[simp] theorem tNEK_neg : φ.neg.tNEK = φ.tNEK.neg := by
  simp only [neg_def, NEKFormula.neg_def, tNEK_imp, tNEK_bot]
end
@[simp] theorem tNEK_all {n} (φ : ECIFormula L α (n + 1)) : (all φ).tNEK = .all .int φ.tNEK := rfl
@[simp] theorem tNEK_ex {n} (φ : ECIFormula L α (n + 1)) : (ex φ).tNEK = .ex .int φ.tNEK := rfl
@[simp] theorem tNEK_classical_all {n} (φ : ECIFormula L α (n + 1)) :
    (all φ).classical.tNEK = .all .class φ.tNEK := rfl
@[simp] theorem tNEK_classical_ex {n} (φ : ECIFormula L α (n + 1)) :
    (ex φ).classical.tNEK = .ex .class φ.tNEK := rfl

/-- The translation `tNEK` commutes with bound-variable substitution. -/
theorem tNEK_substBound {n m : ℕ} (φ : ECIFormula L α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).tNEK = φ.tNEK.substBound σ := by
  fun_induction tNEK φ generalizing m with
  | case1 | case2 | case8 | case9 => simp
  | case3 _ _ _ ih₁ ih₂ | case4 _ _ _ ih₁ ih₂ | case5 _ _ _ ih₁ ih₂
  | case10 _ _ _ ih₁ ih₂ | case11 _ _ _ ih₁ ih₂ | case12 _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | case6 _ _ ih | case7 _ _ ih | case13 _ _ ih | case14 _ _ ih => simp [ih]
  | case15 _ _ ih =>
    rw [substBound_classical, substBound_classical, tNEK_classical_classical,
      ← substBound_classical, ih]

/-- The translation `tNEK` commutes with `weakenLast`. -/
theorem tNEK_weakenLast {n : ℕ} (φ : ECIFormula L α n) : φ.weakenLast.tNEK = φ.tNEK.weakenLast := by
  simp only [weakenLast_def, NEKFormula.weakenLast_def, tNEK_substBound]

/-- The translation `tNEK` commutes with `substLast`. -/
theorem tNEK_substLast {n : ℕ} (φ : ECIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substLast t).tNEK = φ.tNEK.substLast t := by
  simp only [substLast_def, NEKFormula.substLast_def, tNEK_substBound]

/-- Full-language variant of `tNEK`, mapping `(∀x A)^c` to `¬¬ ∀_i x A`. -/
def tNEKFull : ∀ {n : ℕ}, ECIFormula L α n → NEKFormula L α n
  | _, .atom R ts => .atom .int R ts
  | _, .bot => .bot
  | _, .and φ ψ => .and .int φ.tNEKFull ψ.tNEKFull
  | _, .or φ ψ => .or .int φ.tNEKFull ψ.tNEKFull
  | _, .imp φ ψ => .imp .int φ.tNEKFull ψ.tNEKFull
  | _, .all φ => .all .int φ.tNEKFull
  | _, .ex φ => .ex .int φ.tNEKFull
  | _, .classical (.atom R ts) => .atom .class R ts
  | _, .classical .bot => .bot
  | _, .classical (.and φ ψ) => .and .class φ.tNEKFull ψ.tNEKFull
  | _, .classical (.or φ ψ) => .or .class φ.tNEKFull ψ.tNEKFull
  | _, .classical (.imp φ ψ) => .imp .class φ.tNEKFull ψ.tNEKFull
  | _, .classical (.all φ) => (NEKFormula.all .int φ.tNEKFull).neg.neg
  | _, .classical (.ex φ) => .ex .class φ.tNEKFull
  | _, .classical (.classical φ) => φ.classical.tNEKFull

section
variable {n : ℕ} (φ ψ : ECIFormula L α n)
@[simp] theorem tNEKFull_atom {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts : ECIFormula L α n).tNEKFull = .atom .int R ts := rfl
@[simp] theorem tNEKFull_bot : (bot : ECIFormula L α n).tNEKFull = .bot := rfl
@[simp] theorem tNEKFull_and : (φ.and ψ).tNEKFull = .and .int φ.tNEKFull ψ.tNEKFull := rfl
@[simp] theorem tNEKFull_or : (φ.or ψ).tNEKFull = .or .int φ.tNEKFull ψ.tNEKFull := rfl
@[simp] theorem tNEKFull_imp : (φ.imp ψ).tNEKFull = .imp .int φ.tNEKFull ψ.tNEKFull := rfl
@[simp] theorem tNEKFull_classical_atom {l} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom R ts : ECIFormula L α n).classical.tNEKFull = .atom .class R ts := rfl
@[simp] theorem tNEKFull_classical_bot : (bot : ECIFormula L α n).classical.tNEKFull = .bot := rfl
@[simp] theorem tNEKFull_classical_and :
    (φ.and ψ).classical.tNEKFull = .and .class φ.tNEKFull ψ.tNEKFull := rfl
@[simp] theorem tNEKFull_classical_or :
    (φ.or ψ).classical.tNEKFull = .or .class φ.tNEKFull ψ.tNEKFull := rfl
@[simp] theorem tNEKFull_classical_imp :
    (φ.imp ψ).classical.tNEKFull = .imp .class φ.tNEKFull ψ.tNEKFull := rfl
@[simp] theorem tNEKFull_classical_classical :
    φ.classical.classical.tNEKFull = φ.classical.tNEKFull := rfl
@[simp] theorem tNEKFull_neg : φ.neg.tNEKFull = φ.tNEKFull.neg := by
  simp only [neg_def, NEKFormula.neg_def, tNEKFull_imp, tNEKFull_bot]
end
@[simp] theorem tNEKFull_all {n} (φ : ECIFormula L α (n + 1)) :
    (all φ).tNEKFull = .all .int φ.tNEKFull := rfl
@[simp] theorem tNEKFull_ex {n} (φ : ECIFormula L α (n + 1)) :
    (ex φ).tNEKFull = .ex .int φ.tNEKFull := rfl
@[simp] theorem tNEKFull_classical_all {n} (φ : ECIFormula L α (n + 1)) :
    (all φ).classical.tNEKFull = (NEKFormula.all .int φ.tNEKFull).neg.neg := rfl
@[simp] theorem tNEKFull_classical_ex {n} (φ : ECIFormula L α (n + 1)) :
    (ex φ).classical.tNEKFull = .ex .class φ.tNEKFull := rfl

/-- On `∀`-free `ECIFormula`s, `tNEKFull` agrees with `tNEK`. -/
theorem tNEKFull_eq_tNEK_of_isAllFree {n : ℕ} {φ : ECIFormula L α n} (h : φ.IsAllFree) :
    φ.tNEKFull = φ.tNEK := by
  fun_induction tNEKFull φ with
  | case1 | case2 | case8 | case9 => rfl
  | case3 _ _ _ ih₁ ih₂ | case4 _ _ _ ih₁ ih₂ | case5 _ _ _ ih₁ ih₂
  | case10 _ _ _ ih₁ ih₂ | case11 _ _ _ ih₁ ih₂ | case12 _ _ _ ih₁ ih₂ =>
    simp only [isAllFree_classical, isAllFree_and, isAllFree_or, isAllFree_imp] at h
    simp [ih₁ h.1, ih₂ h.2]
  | case6 | case13 => simp at h
  | case7 _ _ ih | case14 _ _ ih => simp [ih h]
  | case15 _ _ ih => exact ih h

/-- The translation `tNEKFull` commutes with bound-variable substitution. -/
theorem tNEKFull_substBound {n m : ℕ} (φ : ECIFormula L α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).tNEKFull = φ.tNEKFull.substBound σ := by
  fun_induction tNEKFull φ generalizing m with
  | case1 | case2 | case8 | case9 => simp
  | case3 _ _ _ ih₁ ih₂ | case4 _ _ _ ih₁ ih₂ | case5 _ _ _ ih₁ ih₂
  | case10 _ _ _ ih₁ ih₂ | case11 _ _ _ ih₁ ih₂ | case12 _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | case6 _ _ ih | case7 _ _ ih | case13 _ _ ih | case14 _ _ ih => simp [ih]
  | case15 _ _ ih =>
    rw [substBound_classical, substBound_classical, tNEKFull_classical_classical,
      ← substBound_classical, ih]

/-- The translation `tNEKFull` commutes with `weakenLast`. -/
theorem tNEKFull_weakenLast {n : ℕ} (φ : ECIFormula L α n) :
    φ.weakenLast.tNEKFull = φ.tNEKFull.weakenLast := by
  simp only [weakenLast_def, NEKFormula.weakenLast_def, tNEKFull_substBound]

/-- The translation `tNEKFull` commutes with `substLast`. -/
theorem tNEKFull_substLast {n : ℕ} (φ : ECIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substLast t).tNEKFull = φ.tNEKFull.substLast t := by
  simp only [substLast_def, NEKFormula.substLast_def, tNEKFull_substBound]

end ECIFormula

namespace NEKFormula

/-- Reverse translation `sECI` from `NEKFormula` to `ECIFormula`, interpreting `∀_c x A` as
`¬∃x ¬A` and classical connectives via `.classical`. -/
def sECI : ∀ {n : ℕ}, NEKFormula L α n → ECIFormula L α n
  | _, .atom .int R ts => .atom R ts
  | _, .atom .class R ts => (ECIFormula.atom R ts).classical
  | _, .bot => .bot
  | _, .and .int φ ψ => .and φ.sECI ψ.sECI
  | _, .and .class φ ψ => (ECIFormula.and φ.sECI ψ.sECI).classical
  | _, .or .int φ ψ => .or φ.sECI ψ.sECI
  | _, .or .class φ ψ => (ECIFormula.or φ.sECI ψ.sECI).classical
  | _, .imp .int φ ψ => .imp φ.sECI ψ.sECI
  | _, .imp .class φ ψ => (ECIFormula.imp φ.sECI ψ.sECI).classical
  | _, .all .int φ => .all φ.sECI
  | _, .all .class φ => (ECIFormula.ex φ.sECI.neg).neg
  | _, .ex .int φ => .ex φ.sECI
  | _, .ex .class φ => (ECIFormula.ex φ.sECI).classical

section
variable {n : ℕ} (φ ψ : NEKFormula L α n)
@[simp] theorem sECI_atom_int {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom .int R ts : NEKFormula L α n).sECI = .atom R ts := rfl
@[simp] theorem sECI_atom_class {l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (atom .class R ts : NEKFormula L α n).sECI = (ECIFormula.atom R ts).classical := rfl
@[simp] theorem sECI_bot : (bot : NEKFormula L α n).sECI = .bot := rfl
@[simp] theorem sECI_and_int : (and .int φ ψ).sECI = .and φ.sECI ψ.sECI := rfl
@[simp] theorem sECI_and_class :
    (and .class φ ψ).sECI = (ECIFormula.and φ.sECI ψ.sECI).classical := rfl
@[simp] theorem sECI_or_int : (or .int φ ψ).sECI = .or φ.sECI ψ.sECI := rfl
@[simp] theorem sECI_or_class : (or .class φ ψ).sECI = (ECIFormula.or φ.sECI ψ.sECI).classical :=
  rfl
@[simp] theorem sECI_imp_int : (imp .int φ ψ).sECI = .imp φ.sECI ψ.sECI := rfl
@[simp] theorem sECI_imp_class :
    (imp .class φ ψ).sECI = (ECIFormula.imp φ.sECI ψ.sECI).classical := rfl
@[simp] theorem sECI_neg : φ.neg.sECI = φ.sECI.neg := by
  simp only [neg_def, ECIFormula.neg_def, sECI_imp_int, sECI_bot]
end
@[simp] theorem sECI_all_int {n} (φ : NEKFormula L α (n + 1)) : (all .int φ).sECI = .all φ.sECI :=
  rfl
@[simp] theorem sECI_all_class {n} (φ : NEKFormula L α (n + 1)) :
    (all .class φ).sECI = (ECIFormula.ex φ.sECI.neg).neg := rfl
@[simp] theorem sECI_ex_int {n} (φ : NEKFormula L α (n + 1)) : (ex .int φ).sECI = .ex φ.sECI := rfl
@[simp] theorem sECI_ex_class {n} (φ : NEKFormula L α (n + 1)) :
    (ex .class φ).sECI = (ECIFormula.ex φ.sECI).classical := rfl

/-- The translation `sECI` commutes with bound-variable substitution. -/
theorem sECI_substBound {n m : ℕ} (φ : NEKFormula L α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).sECI = φ.sECI.substBound σ := by
  induction φ generalizing m with
  | atom md => cases md <;> simp
  | bot => simp
  | and md _ _ ih₁ ih₂ | or md _ _ ih₁ ih₂ | imp md _ _ ih₁ ih₂ => cases md <;> simp [ih₁, ih₂]
  | all md _ ih | ex md _ ih => cases md <;> simp [ih]

/-- The translation `sECI` commutes with `weakenLast`. -/
theorem sECI_weakenLast {n : ℕ} (φ : NEKFormula L α n) : φ.weakenLast.sECI = φ.sECI.weakenLast := by
  simp only [weakenLast_def, ECIFormula.weakenLast_def, sECI_substBound]

/-- The translation `sECI` commutes with `substLast`. -/
theorem sECI_substLast {n : ℕ} (φ : NEKFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substLast t).sECI = φ.sECI.substLast t := by
  simp only [substLast_def, ECIFormula.substLast_def, sECI_substBound]

/-- Translating a `∀`-free `ECIFormula` via `tNEK` and back via `sECI` stays `∀`-free. -/
theorem isAllFree_sECI_tNEK {n : ℕ} {φ : ECIFormula L α n} (h : φ.IsAllFree) :
    φ.tNEK.sECI.IsAllFree := by
  fun_induction ECIFormula.tNEK φ with
  | case1 | case2 | case8 | case9 => simp
  | case3 _ _ _ ih₁ ih₂ | case4 _ _ _ ih₁ ih₂ | case5 _ _ _ ih₁ ih₂
  | case10 _ _ _ ih₁ ih₂ | case11 _ _ _ ih₁ ih₂ | case12 _ _ _ ih₁ ih₂ =>
    simp only [ECIFormula.isAllFree_classical, ECIFormula.isAllFree_and,
      ECIFormula.isAllFree_or, ECIFormula.isAllFree_imp] at h
    simp [ih₁ h.1, ih₂ h.2]
  | case6 | case13 => simp at h
  | case7 _ _ ih | case14 _ _ ih => simp [ih h]
  | case15 _ _ ih => exact ih h

end NEKFormula

end Papers.arxiv_2605_02450
