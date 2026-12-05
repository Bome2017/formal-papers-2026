module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Kubyshkina and Mattia Petrolo,
   "Ignorance with(out) Grasping", arXiv:2603.09569 (arXiv:2603.09569v1,
   Ignorance_without_grasping.tex), https://arxiv.org/abs/2603.09569v1. Original paper copyright
   (c) 2026 Ekaterina Kubyshkina and Mattia Petrolo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Logic.Modal.Contingency
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2603_09569.TopicModels

/-!
# Hyperintensional Ignorance Whether (HIW): Syntax, Semantics, and Soundness

Formalizes $\mathcal{L}_{I^w}$, topic-sensitive Kripke semantics, the William III countermodel,
the Hilbert calculus `HIW`, the repaired calculus `HIWRepaired` (with `box_iw`), and soundness
under standard Lean axioms for Ekaterina Kubyshkina and Mattia Petrolo, *Ignorance with(out)
Grasping* (`arXiv:2603.09569v1`).

## Main declarations

- `Papers.arxiv_2603_09569.HIWFormula`, `HIWFormula.topic`, `HIWFormula.bar`,
  `HIWFormula.evalBool`, `HIWFormula.IsPropTautology`, `HIWFormula.Satisfies`,
  `HIWFormula.ValidInModel`, `HIWFormula.ValidInClass`, `HIWFormula.IsValid`.
- `Papers.arxiv_2603_09569.williamHIWModel`, `exists_williamHIW_witness`.
- `Papers.arxiv_2603_09569.HIWProves`, `HIWRepairedProves`, `HIWProves.toRepaired`,
  `HIWRepairedProves.validInModel`, `HIWRepairedProves.isValid`, `HIWProves.validInModel`,
  `HIWProves.isValid`.

## Source correspondence

- `Ignorance_without_grasping.tex` (Section 3.1, lines 254–414; Appendix A.1,
  lines 795–834).

## Formalization Notes

`HIWRepairedProves` adjoins the omitted `box_iw` axiom (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2603_09569

section HIWLanguage

universe u v t w

/-- Formulas of the hyperintensional ignorance-whether language $\mathcal{L}_{I^w}$ over
propositional variables `K`. -/
inductive HIWFormula (K : Type u) : Type u
  | var (p : K) : HIWFormula K
  | neg (φ : HIWFormula K) : HIWFormula K
  | and (φ ψ : HIWFormula K) : HIWFormula K
  | iw (φ : HIWFormula K) : HIWFormula K
  | box (φ : HIWFormula K) : HIWFormula K

namespace HIWFormula

/-- Default formula $p_{\mathrm{default}}$ when `K` is inhabited. -/
instance instInhabited {K : Type u} [Inhabited K] : Inhabited (HIWFormula K) := ⟨var default⟩

/-- When `K` is nonempty, `HIWFormula K` is nontrivial ($p \ne \neg p$). -/
instance instNontrivial {K : Type u} [Nonempty K] : Nontrivial (HIWFormula K) :=
  let ⟨p⟩ := ‹Nonempty K›; ⟨⟨var p, (var p).neg, by rintro ⟨⟩⟩⟩

variable {K : Type u}

/-- Derived disjunction $\phi \vee \psi := \neg(\neg \phi \wedge \neg \psi)$. -/
def or (φ ψ : HIWFormula K) : HIWFormula K := (φ.neg.and ψ.neg).neg
lemma or_def (φ ψ : HIWFormula K) : φ.or ψ = (φ.neg.and ψ.neg).neg := by rfl

/-- Derived material implication $\phi \to \psi := \neg(\phi \wedge \neg \psi)$. -/
def imp (φ ψ : HIWFormula K) : HIWFormula K := (φ.and ψ.neg).neg
lemma imp_def (φ ψ : HIWFormula K) : φ.imp ψ = (φ.and ψ.neg).neg := by rfl

/-- Derived biconditional `φ.iff ψ := (φ.imp ψ).and (ψ.imp φ)`. -/
def iff (φ ψ : HIWFormula K) : HIWFormula K := (φ.imp ψ).and (ψ.imp φ)
lemma iff_def (φ ψ : HIWFormula K) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- List of propositional variable occurrences in `φ : HIWFormula K`. -/
def varList : HIWFormula K → List K
  | .var p => [p] | .neg φ => φ.varList | .and φ ψ => φ.varList ++ ψ.varList
  | .iw φ => φ.varList | .box φ => φ.varList
lemma varList_def (φ : HIWFormula K) : φ.varList = match φ with
    | .var p => [p] | .neg ψ => ψ.varList | .and ψ χ => ψ.varList ++ χ.varList
    | .iw ψ => ψ.varList | .box ψ => ψ.varList := by cases φ <;> rfl
@[simp, grind =] theorem varList_var (p : K) : (var p).varList = [p] := by rfl
@[simp, grind =] theorem varList_neg (φ : HIWFormula K) : φ.neg.varList = φ.varList := by rfl
@[simp, grind =] theorem varList_and (φ ψ : HIWFormula K) :
    (φ.and ψ).varList = φ.varList ++ ψ.varList := by rfl
@[simp, grind =] theorem varList_iw (φ : HIWFormula K) : φ.iw.varList = φ.varList := by rfl
@[simp, grind =] theorem varList_box (φ : HIWFormula K) : φ.box.varList = φ.varList := by rfl

/-- Every formula in $\mathcal{L}_{I^w}$ contains at least one variable occurrence. -/
theorem varList_ne_nil (φ : HIWFormula K) : φ.varList ≠ [] := by
  induction φ with
  | var => simp
  | neg _ ih | iw _ ih | box _ ih => exact ih
  | and _ _ ih₁ _ => exact List.append_ne_nil_of_left_ne_nil ih₁ _

/-- Set of propositional variables occurring in `φ : HIWFormula K`. -/
def varSet (φ : HIWFormula K) : Set K := {p | p ∈ φ.varList}
lemma varSet_def (φ : HIWFormula K) : φ.varSet = {p | p ∈ φ.varList} := by rfl
theorem mem_varSet_iff {φ : HIWFormula K} {p : K} : p ∈ φ.varSet ↔ p ∈ φ.varList := by rfl

/-- Every formula in $\mathcal{L}_{I^w}$ has a nonempty variable set. -/
theorem varSet_nonempty (φ : HIWFormula K) : φ.varSet.Nonempty :=
  List.exists_mem_of_ne_nil _ φ.varList_ne_nil

section VarSet
variable (φ ψ : HIWFormula K)
@[simp, grind =] theorem varSet_var (p : K) : (var p).varSet = {p} := by ext; simp [varSet]
@[simp, grind =] theorem varSet_neg : φ.neg.varSet = φ.varSet := by rfl
@[simp, grind =] theorem varSet_and :
    (φ.and ψ).varSet = φ.varSet ∪ ψ.varSet := by ext; simp [varSet]
@[simp, grind =] theorem varSet_or : (φ.or ψ).varSet = φ.varSet ∪ ψ.varSet := by simp [or_def]
@[simp, grind =] theorem varSet_imp : (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := by simp [imp_def]
@[simp, grind =] theorem varSet_iff : (φ.iff ψ).varSet = φ.varSet ∪ ψ.varSet := by
  ext; simp only [iff_def, varSet_and, varSet_imp, Set.mem_union]; tauto
@[simp, grind =] theorem varSet_iw : φ.iw.varSet = φ.varSet := by rfl
@[simp, grind =] theorem varSet_box : φ.box.varSet = φ.varSet := by rfl
end VarSet

section Vars
variable [DecidableEq K]
/-- Finset of propositional variables occurring in `φ : HIWFormula K`. -/
def vars (φ : HIWFormula K) : Finset K := φ.varList.toFinset
lemma vars_def (φ : HIWFormula K) : φ.vars = φ.varList.toFinset := by rfl
theorem mem_vars_iff {φ : HIWFormula K} {p : K} : p ∈ φ.vars ↔ p ∈ φ.varList := List.mem_toFinset
theorem mem_vars_iff_mem_varSet {φ : HIWFormula K} {p : K} :
    p ∈ φ.vars ↔ p ∈ φ.varSet := List.mem_toFinset
/-- Every formula in $\mathcal{L}_{I^w}$ has a nonempty variable finset. -/
theorem vars_nonempty (φ : HIWFormula K) : φ.vars.Nonempty :=
  let ⟨p, hp⟩ := φ.varSet_nonempty; ⟨p, mem_vars_iff_mem_varSet.mpr hp⟩
variable (φ ψ : HIWFormula K)
@[simp, grind =] theorem vars_var (p : K) : (var p).vars = {p} := by simp [vars]
@[simp, grind =] theorem vars_neg : φ.neg.vars = φ.vars := by rfl
@[simp, grind =] theorem vars_and : (φ.and ψ).vars = φ.vars ∪ ψ.vars := by ext; simp [vars]
@[simp, grind =] theorem vars_or : (φ.or ψ).vars = φ.vars ∪ ψ.vars := by simp [or_def]
@[simp, grind =] theorem vars_imp : (φ.imp ψ).vars = φ.vars ∪ ψ.vars := by simp [imp_def]
@[simp, grind =] theorem vars_iff : (φ.iff ψ).vars = φ.vars ∪ ψ.vars := by
  ext; simp only [iff_def, vars_and, vars_imp, Finset.mem_union]; tauto
@[simp, grind =] theorem vars_iw : φ.iw.vars = φ.vars := by rfl
@[simp, grind =] theorem vars_box : φ.box.vars = φ.vars := by rfl
end Vars

/-- Topic extension $t(\phi)$ of an atomic topic assignment `t : K → T` to `HIWFormula K`. -/
def topic {T : Type t} [SemilatticeSup T] (t : K → T) : HIWFormula K → T
  | .var p => t p | .neg φ => φ.topic t | .and φ ψ => φ.topic t ⊔ ψ.topic t
  | .iw φ => φ.topic t | .box φ => φ.topic t
section Topic
variable {T : Type t} [SemilatticeSup T] (t : K → T) (φ ψ : HIWFormula K)
lemma topic_def : φ.topic t = match φ with
    | .var p => t p | .neg ψ => ψ.topic t | .and ψ χ => ψ.topic t ⊔ χ.topic t
    | .iw ψ => ψ.topic t | .box ψ => ψ.topic t := by cases φ <;> rfl
@[simp, grind =] theorem topic_var (p : K) : (var p).topic t = t p := by rfl
@[simp, grind =] theorem topic_neg : φ.neg.topic t = φ.topic t := by rfl
@[simp, grind =] theorem topic_and : (φ.and ψ).topic t = φ.topic t ⊔ ψ.topic t := by rfl
@[simp, grind =] theorem topic_iw : φ.iw.topic t = φ.topic t := by rfl
@[simp, grind =] theorem topic_box : φ.box.topic t = φ.topic t := by rfl
@[simp, grind =] theorem topic_or : (φ.or ψ).topic t = φ.topic t ⊔ ψ.topic t := by rfl
@[simp, grind =] theorem topic_imp : (φ.imp ψ).topic t = φ.topic t ⊔ ψ.topic t := by rfl
@[simp, grind =] theorem topic_iff : (φ.iff ψ).topic t = φ.topic t ⊔ ψ.topic t := by
  simp [iff_def, sup_comm]
end Topic

/-- A formula topic lies below `x` iff every variable topic in `φ.varSet` lies below `x`. -/
theorem topic_le_iff_forall_varSet {T : Type t} [SemilatticeSup T] {t : K → T}
    {φ : HIWFormula K} {x : T} : φ.topic t ≤ x ↔ ∀ p ∈ φ.varSet, t p ≤ x := by
  induction φ with
  | var p => simp
  | neg _ ih | iw _ ih | box _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, or_imp, forall_and]

/-- Topic monotonicity: `ψ.varSet ⊆ φ.varSet` implies `ψ.topic t ≤ φ.topic t`. -/
theorem topic_le_of_varSet_subset {T : Type t} [SemilatticeSup T] {t : K → T}
    {φ ψ : HIWFormula K} (h : ψ.varSet ⊆ φ.varSet) : ψ.topic t ≤ φ.topic t :=
  topic_le_iff_forall_varSet.mpr fun p hp ↦ topic_le_iff_forall_varSet.mp le_rfl p (h hp)

/-- Agreement of `HIWFormula.topic` with the nonempty finset supremum over `φ.vars`. -/
theorem topic_eq_finset_sup' [DecidableEq K] {T : Type t} [SemilatticeSup T] (t : K → T)
    (φ : HIWFormula K) : φ.topic t = φ.vars.sup' φ.vars_nonempty t :=
  le_antisymm
    (topic_le_iff_forall_varSet.mpr fun _ hp ↦ Finset.le_sup' t (mem_vars_iff_mem_varSet.mpr hp))
    (Finset.sup'_le _ _ fun _ hp ↦ topic_le_iff_forall_varSet.mp le_rfl _
      (mem_vars_iff_mem_varSet.mp hp))

/-- Atomic excluded middle tautology $p \vee \neg p$. -/
def emVar (p : K) : HIWFormula K := (var p).or (var p).neg
lemma emVar_def (p : K) : emVar p = (var p).or (var p).neg := by rfl
@[simp, grind =] theorem varSet_emVar (p : K) : (emVar p).varSet = {p} := by simp [emVar_def]
@[simp, grind =] theorem topic_emVar {T : Type t} [SemilatticeSup T] (t : K → T) (p : K) :
    (emVar p).topic t = t p := by simp [emVar_def]

/-- Right-associated conjunction of mapped formulas over a nonempty list. -/
def nonemptyConjMap {α : Type v} (f : α → HIWFormula K) : (l : List α) → l ≠ [] → HIWFormula K
  | [a], _ => f a
  | a :: b :: tl, _ => (f a).and (nonemptyConjMap f (b :: tl) (List.cons_ne_nil _ _))
section NonemptyConj
variable {α : Type v} (f : α → HIWFormula K)
lemma nonemptyConjMap_def (l : List α) (hl : l ≠ []) :
    nonemptyConjMap f l hl = match l, hl with
      | [a], _ => f a
      | a :: b :: tl, _ => (f a).and (nonemptyConjMap f (b :: tl) (List.cons_ne_nil _ _)) := by
  cases l with | nil => exact absurd rfl hl | cons _ tl => cases tl <;> rfl
@[simp, grind =] theorem nonemptyConjMap_singleton (a : α) (hl : [a] ≠ []) :
    nonemptyConjMap f [a] hl = f a := by rfl
@[simp, grind =] theorem nonemptyConjMap_cons_cons (a b : α) (tl : List α)
    (hl : a :: b :: tl ≠ []) : nonemptyConjMap f (a :: b :: tl) hl =
      (f a).and (nonemptyConjMap f (b :: tl) (List.cons_ne_nil _ _)) := by rfl
end NonemptyConj

/-- Conjunction of a nonempty list of `HIWFormula` formulas. -/
def nonemptyConj (l : List (HIWFormula K)) (hl : l ≠ []) : HIWFormula K := nonemptyConjMap id l hl
lemma nonemptyConj_def (l : List (HIWFormula K)) (hl : l ≠ []) :
    nonemptyConj l hl = nonemptyConjMap id l hl := by rfl
@[simp, grind =] theorem nonemptyConj_singleton (a : HIWFormula K) (hl : [a] ≠ []) :
    nonemptyConj [a] hl = a := by rfl
@[simp, grind =] theorem nonemptyConj_cons_cons (a b : HIWFormula K) (tl : List (HIWFormula K))
    (hl : a :: b :: tl ≠ []) : nonemptyConj (a :: b :: tl) hl =
      a.and (nonemptyConj (b :: tl) (List.cons_ne_nil _ _)) := by rfl

/-- Indexed finite conjunction $\bigwedge_{j=1}^k \phi_j$ for `k ≥ 1` (`Fin (k + 1)`). -/
def finConj : {k : ℕ} → (Fin (k + 1) → HIWFormula K) → HIWFormula K
  | 0, φ => φ 0 | _ + 1, φ => (φ 0).and (finConj fun i ↦ φ i.succ)
lemma finConj_def {k : ℕ} (φ : Fin (k + 1) → HIWFormula K) :
    finConj φ = match k with
      | 0 => φ 0 | _ + 1 => (φ 0).and (finConj fun i ↦ φ i.succ) := by cases k <;> rfl
@[simp, grind =] theorem finConj_zero (φ : Fin 1 → HIWFormula K) : finConj φ = φ 0 := by rfl
@[simp, grind =] theorem finConj_succ {k : ℕ} (φ : Fin (k + 2) → HIWFormula K) :
    finConj φ = (φ 0).and (finConj fun i ↦ φ i.succ) := by rfl

/-- Variable set of an indexed finite conjunction `finConj`. -/
@[simp] theorem varSet_finConj {k : ℕ} (φ : Fin (k + 1) → HIWFormula K) :
    (finConj φ).varSet = ⋃ i : Fin (k + 1), (φ i).varSet := by
  induction k with
  | zero => ext p; simp
  | succ k ih => rw [finConj_succ, varSet_and, ih]; ext p; simp [Fin.exists_fin_succ]

/-- Syntactic grasping witness $\bar{\phi}$ over `φ.varList`. -/
def bar (φ : HIWFormula K) : HIWFormula K := nonemptyConjMap emVar φ.varList φ.varList_ne_nil
lemma bar_def (φ : HIWFormula K) :
    φ.bar = nonemptyConjMap emVar φ.varList φ.varList_ne_nil := by rfl
@[simp] theorem bar_var (p : K) : (var p).bar = (var p).or (var p).neg := by rfl

private lemma mem_varList_nonemptyConjMap_emVar (l : List K) (hl : l ≠ []) (p : K) :
    p ∈ (nonemptyConjMap emVar l hl).varList ↔ p ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a tl ih => cases tl with
    | nil => simp [emVar_def, or_def]
    | cons b tl' => simp [ih (List.cons_ne_nil b tl'), emVar_def, or_def]

/-- Variable set preservation for `HIWFormula.bar`: `φ.bar.varSet = φ.varSet`. -/
@[simp] theorem varSet_bar (φ : HIWFormula K) : φ.bar.varSet = φ.varSet := by
  ext p; exact mem_varList_nonemptyConjMap_emVar φ.varList φ.varList_ne_nil p

/-- Topic preservation for `HIWFormula.bar`: `φ.bar.topic t = φ.topic t`. -/
@[simp] theorem topic_bar {T : Type t} [SemilatticeSup T] (t : K → T) (φ : HIWFormula K) :
    φ.bar.topic t = φ.topic t :=
  le_antisymm (topic_le_of_varSet_subset φ.varSet_bar.subset)
    (topic_le_of_varSet_subset φ.varSet_bar.superset)

/-- Boolean truth evaluation of `HIWFormula K` on atomic and modal subformulas. -/
def evalBool (ν : HIWFormula K → Bool) : HIWFormula K → Bool
  | .var p => ν (.var p) | .neg φ => !(φ.evalBool ν)
  | .and φ ψ => (φ.evalBool ν) && (ψ.evalBool ν)
  | .iw φ => ν (.iw φ) | .box φ => ν (.box φ)

section EvalBool
variable (ν : HIWFormula K → Bool) (φ ψ : HIWFormula K)
lemma evalBool_def : φ.evalBool ν = match φ with
    | .var p => ν (.var p) | .neg ψ => !(ψ.evalBool ν)
    | .and ψ χ => (ψ.evalBool ν) && (χ.evalBool ν)
    | .iw ψ => ν (.iw ψ) | .box ψ => ν (.box ψ) := by cases φ <;> rfl
@[simp, grind =] theorem evalBool_var (p : K) : (var p).evalBool ν = ν (.var p) := by rfl
@[simp, grind =] theorem evalBool_neg : φ.neg.evalBool ν = !(φ.evalBool ν) := by rfl
@[simp, grind =] theorem evalBool_and :
    (φ.and ψ).evalBool ν = (φ.evalBool ν && ψ.evalBool ν) := by rfl
@[simp, grind =] theorem evalBool_or :
    (φ.or ψ).evalBool ν = (φ.evalBool ν || ψ.evalBool ν) := by
  rw [or_def, evalBool_neg, evalBool_and, evalBool_neg, evalBool_neg]
  cases φ.evalBool ν <;> cases ψ.evalBool ν <;> rfl
@[simp, grind =] theorem evalBool_imp :
    (φ.imp ψ).evalBool ν = (!(φ.evalBool ν) || ψ.evalBool ν) := by
  rw [imp_def, evalBool_neg, evalBool_and, evalBool_neg]
  cases φ.evalBool ν <;> cases ψ.evalBool ν <;> rfl
@[simp, grind =] theorem evalBool_iff :
    (φ.iff ψ).evalBool ν = (φ.evalBool ν == ψ.evalBool ν) := by
  rw [iff_def, evalBool_and, evalBool_imp, evalBool_imp]
  cases φ.evalBool ν <;> cases ψ.evalBool ν <;> rfl
@[simp, grind =] theorem evalBool_iw : φ.iw.evalBool ν = ν (.iw φ) := by rfl
@[simp, grind =] theorem evalBool_box : φ.box.evalBool ν = ν (.box φ) := by rfl
end EvalBool

/-- Boolean evaluation of an indexed finite conjunction `finConj`. -/
@[simp, grind =] theorem evalBool_finConj (ν : HIWFormula K → Bool) {k : ℕ}
    (φ : Fin (k + 1) → HIWFormula K) :
    (finConj φ).evalBool ν = true ↔ ∀ i : Fin (k + 1), (φ i).evalBool ν = true := by
  induction k with | zero => simp | succ k ih => simp [Fin.forall_fin_succ, ih]

/-- Classical propositional tautology predicate for `HIWFormula K`. -/
def IsPropTautology (φ : HIWFormula K) : Prop := ∀ ν : HIWFormula K → Bool, φ.evalBool ν = true
lemma isPropTautology_def (φ : HIWFormula K) :
    φ.IsPropTautology = (∀ ν : HIWFormula K → Bool, φ.evalBool ν = true) := by rfl
@[simp, grind =] theorem isPropTautology_iff {φ : HIWFormula K} :
    φ.IsPropTautology ↔ ∀ ν : HIWFormula K → Bool, φ.evalBool ν = true := by rfl

/-- Tarskian satisfaction $(M, w) \models \phi$ for `HIWFormula` on a topic-sensitive model. -/
def Satisfies {W : Type w} {T : Type t} [SemilatticeSup T]
    (M : TopicSensitiveModel K W T) (w : W) : HIWFormula K → Prop
  | .var p => w ∈ M.val p | .neg φ => ¬ φ.Satisfies M w
  | .and φ ψ => φ.Satisfies M w ∧ ψ.Satisfies M w | .box φ => ∀ w' : W, φ.Satisfies M w'
  | .iw φ => ¬ (φ.topic M.topic.topicAssign ≤ M.topic.grasped) ∨
      ((∃ w' : W, (w, w') ∈ M.rel ∧ φ.Satisfies M w') ∧
        (∃ w'' : W, (w, w'') ∈ M.rel ∧ ¬ φ.Satisfies M w''))
lemma satisfies_def {W : Type w} {T : Type t} [SemilatticeSup T]
    (M : TopicSensitiveModel K W T) (w : W) (φ : HIWFormula K) :
    φ.Satisfies M w = match φ with
      | .var p => w ∈ M.val p | .neg ψ => ¬ ψ.Satisfies M w
      | .and ψ χ => ψ.Satisfies M w ∧ χ.Satisfies M w | .box ψ => ∀ w' : W, ψ.Satisfies M w'
      | .iw ψ => ¬ (ψ.topic M.topic.topicAssign ≤ M.topic.grasped) ∨
          ((∃ w' : W, (w, w') ∈ M.rel ∧ ψ.Satisfies M w') ∧
            (∃ w'' : W, (w, w'') ∈ M.rel ∧ ¬ ψ.Satisfies M w'')) := by cases φ <;> rfl

section Semantics
variable {W : Type w} {T : Type t} [SemilatticeSup T] {M : TopicSensitiveModel K W T} {w : W}
section SatisfiesSimp
variable {φ ψ : HIWFormula K}
@[simp, grind =] theorem satisfies_var {p : K} : (var p).Satisfies M w ↔ w ∈ M.val p := by rfl
@[simp, grind =] theorem satisfies_neg : φ.neg.Satisfies M w ↔ ¬ φ.Satisfies M w := by rfl
@[simp, grind =] theorem satisfies_and :
    (φ.and ψ).Satisfies M w ↔ φ.Satisfies M w ∧ ψ.Satisfies M w := by rfl
@[simp, grind =] theorem satisfies_or :
    (φ.or ψ).Satisfies M w ↔ φ.Satisfies M w ∨ ψ.Satisfies M w := by
  simp only [or_def, satisfies_neg, satisfies_and]; tauto
@[simp, grind =] theorem satisfies_imp :
    (φ.imp ψ).Satisfies M w ↔ (φ.Satisfies M w → ψ.Satisfies M w) := by
  simp only [imp_def, satisfies_neg, satisfies_and]; tauto
@[simp, grind =] theorem satisfies_iff :
    (φ.iff ψ).Satisfies M w ↔ (φ.Satisfies M w ↔ ψ.Satisfies M w) := by
  simp only [iff_def, satisfies_and, satisfies_imp]; tauto
@[simp, grind =] theorem satisfies_box : φ.box.Satisfies M w ↔ ∀ w', φ.Satisfies M w' := by rfl
@[simp, grind =] theorem satisfies_iw :
    φ.iw.Satisfies M w ↔ ¬ (φ.topic M.topic.topicAssign ≤ M.topic.grasped) ∨
      ((∃ w' : W, (w, w') ∈ M.rel ∧ φ.Satisfies M w') ∧
        (∃ w'' : W, (w, w'') ∈ M.rel ∧ ¬ φ.Satisfies M w'')) := by rfl
/-- Compatibility of `HIWFormula.iw` satisfaction with `SetRel.contingent`. -/
theorem satisfies_iw_iff_contingent :
    φ.iw.Satisfies M w ↔ ¬ (φ.topic M.topic.topicAssign ≤ M.topic.grasped) ∨
      w ∈ M.rel.contingent {v | φ.Satisfies M v} := by rfl
/-- Negated `I^w` satisfaction characterization: topic grasped and all successors agree on `φ`. -/
theorem satisfies_neg_iw_iff :
    φ.iw.neg.Satisfies M w ↔ φ.topic M.topic.topicAssign ≤ M.topic.grasped ∧
      ((∀ w' : W, (w, w') ∈ M.rel → φ.Satisfies M w') ∨
        (∀ w' : W, (w, w') ∈ M.rel → ¬ φ.Satisfies M w')) := by
  simp only [satisfies_neg, satisfies_iw, not_or, not_not, not_and_or]; push Not; simp [or_comm]
end SatisfiesSimp

/-- Satisfaction of an indexed finite conjunction `finConj`. -/
@[simp, grind =] theorem satisfies_finConj {k : ℕ} {φ : Fin (k + 1) → HIWFormula K} :
    (finConj φ).Satisfies M w ↔ ∀ i : Fin (k + 1), (φ i).Satisfies M w := by
  induction k with | zero => simp | succ k ih => simp [Fin.forall_fin_succ, ih]

/-- Every world of every topic-sensitive model satisfies the grasping tautology `φ.bar`. -/
theorem satisfies_bar (M : TopicSensitiveModel K W T) (w : W) (φ : HIWFormula K) :
    φ.bar.Satisfies M w := by
  suffices ∀ (l : List K) (hl : l ≠ []), (nonemptyConjMap emVar l hl).Satisfies M w from
    this φ.varList φ.varList_ne_nil
  intro l hl; induction l with
  | nil => exact absurd rfl hl
  | cons a tl ih => cases tl with
    | nil => simp [emVar_def, Classical.em]
    | cons b tl' => exact ⟨by simp [emVar_def, Classical.em], ih (List.cons_ne_nil b tl')⟩

/-- Centered grasping equivalence: `M, w ⊨ ¬ I^w \bar{φ}` iff `t(φ) ≤ \mathfrak{K}`. -/
theorem satisfies_neg_iw_bar_iff (M : TopicSensitiveModel K W T) (w : W) (φ : HIWFormula K) :
    φ.bar.iw.neg.Satisfies M w ↔ φ.topic M.topic.topicAssign ≤ M.topic.grasped := by
  simp [satisfies_bar]

/-- Un-grasping equivalence: `M, w ⊨ I^w \bar{φ}` iff `¬ (t(φ) ≤ \mathfrak{K})`. -/
theorem satisfies_iw_bar_iff (M : TopicSensitiveModel K W T) (w : W) (φ : HIWFormula K) :
    φ.bar.iw.Satisfies M w ↔ ¬ (φ.topic M.topic.topicAssign ≤ M.topic.grasped) :=
  not_not.symm.trans (satisfies_neg_iw_bar_iff M w φ).not

/-- Agreement between `evalBool` on decided atomic/modal truth values and `Satisfies`. -/
theorem evalBool_decide_iff_satisfies (M : TopicSensitiveModel K W T) (w : W) (φ : HIWFormula K) :
    φ.evalBool (fun ψ ↦ by classical exact decide (ψ.Satisfies M w)) = true ↔
      φ.Satisfies M w := by
  classical
  induction φ with
  | var => simp | iw => simp | box => simp
  | neg _ ih => simp [Bool.eq_false_iff, ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
end Semantics

section Validity
variable {W : Type w} {T : Type t} [SemilatticeSup T] (M : TopicSensitiveModel K W T)
/-- Validity of `φ : HIWFormula K` in a topic-sensitive model `M`: `∀ w, φ.Satisfies M w`. -/
def ValidInModel (φ : HIWFormula K) : Prop := ∀ w : W, φ.Satisfies M w
lemma validInModel_def (φ : HIWFormula K) : φ.ValidInModel M = ∀ w : W, φ.Satisfies M w := by rfl
@[simp, grind =] theorem validInModel_iff {M : TopicSensitiveModel K W T} {φ : HIWFormula K} :
    φ.ValidInModel M ↔ ∀ w : W, φ.Satisfies M w := by rfl
/-- Modus ponens for model validity `HIWFormula.ValidInModel`. -/
theorem ValidInModel.mp {M : TopicSensitiveModel K W T} {φ ψ : HIWFormula K}
    (himp : (φ.imp ψ).ValidInModel M) (hφ : φ.ValidInModel M) : ψ.ValidInModel M :=
  fun w ↦ satisfies_imp.mp (himp w) (hφ w)
/-- Every classical propositional tautology in `HIWFormula K` holds in every model. -/
theorem IsPropTautology.validInModel {φ : HIWFormula K} (h : φ.IsPropTautology) :
    φ.ValidInModel M := by
  intro w; rw [← evalBool_decide_iff_satisfies M w φ]; exact isPropTautology_iff.mp h _
end Validity

/-- Validity of `φ : HIWFormula K` in a model class `C` with nonempty worlds. -/
def ValidInClass
    (C : ∀ ⦃W : Type w⦄ ⦃T : Type t⦄ [SemilatticeSup T], TopicSensitiveModel K W T → Prop)
    (φ : HIWFormula K) : Prop :=
  ∀ ⦃W : Type w⦄ [Nonempty W] ⦃T : Type t⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
    C M → φ.ValidInModel M
section ValidInClassAPI
variable (C : ∀ ⦃W : Type w⦄ ⦃T : Type t⦄ [SemilatticeSup T], TopicSensitiveModel K W T → Prop)
lemma validInClass_def (φ : HIWFormula K) : φ.ValidInClass C =
    ∀ ⦃W : Type w⦄ [Nonempty W] ⦃T : Type t⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
      C M → φ.ValidInModel M := by rfl
@[simp, grind =] theorem validInClass_iff {C} {φ : HIWFormula K} : φ.ValidInClass C ↔
    ∀ ⦃W : Type w⦄ [Nonempty W] ⦃T : Type t⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
      C M → φ.ValidInModel M := by rfl
end ValidInClassAPI

/-- Universal validity of `φ : HIWFormula K` across all topic-sensitive models. -/
def IsValid (φ : HIWFormula K) : Prop :=
  ∀ ⦃W : Type u⦄ [Nonempty W] ⦃T : Type u⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
    φ.ValidInModel M
lemma isValid_def (φ : HIWFormula K) : φ.IsValid =
    ∀ ⦃W : Type u⦄ [Nonempty W] ⦃T : Type u⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
      φ.ValidInModel M := by rfl
@[simp, grind =] theorem isValid_iff {φ : HIWFormula K} : φ.IsValid ↔
    ∀ ⦃W : Type u⦄ [Nonempty W] ⦃T : Type u⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
      φ.ValidInModel M := by rfl
end HIWFormula
end HIWLanguage

section WilliamModel
universe u
/-- William III two-world, two-topic benchmark model where only `p` is grasped. -/
noncomputable def williamHIWModel {K : Type u} (p : K) : TopicSensitiveModel K Bool Bool where
  rel := {pair | pair.1 = false}
  val _ := Set.univ
  topic := TopicModel.ofGraspedSet {p}
lemma williamHIWModel_def {K : Type u} (p : K) : williamHIWModel p =
    ⟨{pair | pair.1 = false}, fun _ ↦ Set.univ, TopicModel.ofGraspedSet {p}⟩ := by rfl
@[simp, grind =] theorem williamHIWModel_rel {K : Type u} (p : K) :
    (williamHIWModel p).rel = {pair | pair.1 = false} := by rfl
@[simp, grind =] theorem williamHIWModel_val {K : Type u} (p q : K) :
    (williamHIWModel p).val q = Set.univ := by rfl
@[simp, grind =] theorem williamHIWModel_topic {K : Type u} (p : K) :
    (williamHIWModel p).topic = TopicModel.ofGraspedSet {p} := by rfl

/-- In `williamHIWModel p`, $p \leftrightarrow (p \wedge (q \vee \neg q))$ is valid. -/
theorem williamHIWModel_validInModel_equiv {K : Type u} (p q : K) :
    ((HIWFormula.var p).iff
      ((HIWFormula.var p).and ((HIWFormula.var q).or (HIWFormula.var q).neg))).ValidInModel
        (williamHIWModel p) := fun _ ↦ by simp

/-- In `williamHIWModel p` at `w = false`, the agent is not ignorant whether `p`. -/
theorem williamHIWModel_satisfies_neg_iw_var {K : Type u} (p : K) :
    (HIWFormula.var p).iw.neg.Satisfies (williamHIWModel p) false := by simp

/-- In `williamHIWModel p` at `false`, for `q ≠ p`, $I^w (p \wedge (q \vee \neg q))$ holds. -/
theorem williamHIWModel_satisfies_iw_conj {K : Type u} {p q : K} (hpq : p ≠ q) :
    ((HIWFormula.var p).and ((HIWFormula.var q).or (HIWFormula.var q).neg)).iw.Satisfies
      (williamHIWModel p) false := by
  simp only [HIWFormula.satisfies_iw, HIWFormula.topic_and, HIWFormula.topic_var,
    HIWFormula.topic_or, HIWFormula.topic_neg, williamHIWModel_topic]
  exact Or.inl fun hle ↦ hpq ((TopicModel.ofGraspedSet_topicAssign_le_grasped_iff {p} q).mp
    (le_trans le_sup_left (le_trans le_sup_right hle))).symm

/-- Over nontrivial `K`, `williamHIWModel` separates $I^w p$ and
$I^w (p \wedge (q \vee \neg q))$ despite their valid equivalence. -/
theorem exists_williamHIW_witness {K : Type u} [Nontrivial K] :
    ∃ (p q : K) (_ : p ≠ q) (M : TopicSensitiveModel K Bool Bool) (w : Bool),
      ((HIWFormula.var p).iff
        ((HIWFormula.var p).and ((HIWFormula.var q).or (HIWFormula.var q).neg))).ValidInModel M ∧
      (HIWFormula.var p).iw.neg.Satisfies M w ∧
      ((HIWFormula.var p).and ((HIWFormula.var q).or (HIWFormula.var q).neg)).iw.Satisfies M w :=
  let ⟨p, q, hpq⟩ := exists_pair_ne K
  ⟨p, q, hpq, williamHIWModel p, false, williamHIWModel_validInModel_equiv p q,
    williamHIWModel_satisfies_neg_iw_var p, williamHIWModel_satisfies_iw_conj hpq⟩
end WilliamModel

section SystemHIW
universe u t w
variable {K : Type u}

/-- Hilbert system `HIW` for hyperintensional ignorance whether over `HIWFormula K`, comprising
`CPL`, `S5_□`, `I^w ↔`, axioms `A1_{I^w}`–`A7_{I^w}`, and rules `NEC_{I^w}`, `RE_{I^w}`. -/
inductive HIWProves {K : Type u} : HIWFormula K → Prop
  | cpl {φ : HIWFormula K} : φ.IsPropTautology → HIWProves φ
  | mp {φ ψ : HIWFormula K} : HIWProves (φ.imp ψ) → HIWProves φ → HIWProves ψ
  | k_box (φ ψ : HIWFormula K) : HIWProves ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  | t_box (φ : HIWFormula K) : HIWProves (φ.box.imp φ)
  | four_box (φ : HIWFormula K) : HIWProves (φ.box.imp φ.box.box)
  | five_box (φ : HIWFormula K) : HIWProves (φ.box.neg.imp φ.box.neg.box)
  | nec_box {φ : HIWFormula K} : HIWProves φ → HIWProves φ.box
  | iw_iff (φ : HIWFormula K) : HIWProves (φ.iw.iff φ.neg.iw)
  | a1 (φ ψ χ : HIWFormula K) :
      HIWProves (((φ.iw.neg.and ψ.bar.iw.neg).and χ.bar.iw.neg).imp
        ((φ.imp ψ).iw.neg.or (φ.neg.imp χ).iw.neg))
  | a2 (φ : HIWFormula K) : HIWProves (φ.bar.iw.neg.imp (φ.or φ.neg).iw.neg)
  | a3 (φ ψ : HIWFormula K) : HIWProves ((φ.iw.neg.and ψ.iw.neg).imp (φ.and ψ).iw.neg)
  | a4 (φ : HIWFormula K) : HIWProves (φ.bar.iw.neg.imp φ.bar.iw.neg.box)
  | a5 (φ : HIWFormula K) : HIWProves (φ.bar.iw.imp φ.iw)
  | a6 (φ ψ : HIWFormula K) :
      HIWProves ((((φ.imp ψ.neg).iw.neg.and φ.iw.neg).and (ψ.imp φ).iw.neg).imp ψ.iw.neg)
  | a7 {φ ψ : HIWFormula K} : ψ.varSet ⊆ φ.varSet → HIWProves (φ.bar.iw.neg.imp ψ.bar.iw.neg)
  | nec_iw {φ : HIWFormula K} : HIWProves φ → HIWProves (φ.bar.iw.neg.imp φ.iw.neg)
  | re_iw {φ ψ : HIWFormula K} : HIWProves (φ.iff ψ) →
      HIWProves ((φ.bar.iw.neg.and ψ.bar.iw.neg).imp (φ.iw.neg.iff ψ.iw.neg))

/-- Repaired system `HIWRepaired` adjoining `box_iw` to `HIW`. -/
inductive HIWRepairedProves {K : Type u} : HIWFormula K → Prop
  | cpl {φ : HIWFormula K} : φ.IsPropTautology → HIWRepairedProves φ
  | mp {φ ψ : HIWFormula K} :
      HIWRepairedProves (φ.imp ψ) → HIWRepairedProves φ → HIWRepairedProves ψ
  | k_box (φ ψ : HIWFormula K) : HIWRepairedProves ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  | t_box (φ : HIWFormula K) : HIWRepairedProves (φ.box.imp φ)
  | four_box (φ : HIWFormula K) : HIWRepairedProves (φ.box.imp φ.box.box)
  | five_box (φ : HIWFormula K) : HIWRepairedProves (φ.box.neg.imp φ.box.neg.box)
  | nec_box {φ : HIWFormula K} : HIWRepairedProves φ → HIWRepairedProves φ.box
  | iw_iff (φ : HIWFormula K) : HIWRepairedProves (φ.iw.iff φ.neg.iw)
  | a1 (φ ψ χ : HIWFormula K) :
      HIWRepairedProves (((φ.iw.neg.and ψ.bar.iw.neg).and χ.bar.iw.neg).imp
        ((φ.imp ψ).iw.neg.or (φ.neg.imp χ).iw.neg))
  | a2 (φ : HIWFormula K) : HIWRepairedProves (φ.bar.iw.neg.imp (φ.or φ.neg).iw.neg)
  | a3 (φ ψ : HIWFormula K) : HIWRepairedProves ((φ.iw.neg.and ψ.iw.neg).imp (φ.and ψ).iw.neg)
  | a4 (φ : HIWFormula K) : HIWRepairedProves (φ.bar.iw.neg.imp φ.bar.iw.neg.box)
  | a5 (φ : HIWFormula K) : HIWRepairedProves (φ.bar.iw.imp φ.iw)
  | a6 (φ ψ : HIWFormula K) :
      HIWRepairedProves ((((φ.imp ψ.neg).iw.neg.and φ.iw.neg).and (ψ.imp φ).iw.neg).imp ψ.iw.neg)
  | a7 {φ ψ : HIWFormula K} :
      ψ.varSet ⊆ φ.varSet → HIWRepairedProves (φ.bar.iw.neg.imp ψ.bar.iw.neg)
  | nec_iw {φ : HIWFormula K} :
      HIWRepairedProves φ → HIWRepairedProves (φ.bar.iw.neg.imp φ.iw.neg)
  | re_iw {φ ψ : HIWFormula K} : HIWRepairedProves (φ.iff ψ) →
      HIWRepairedProves ((φ.bar.iw.neg.and ψ.bar.iw.neg).imp (φ.iw.neg.iff ψ.iw.neg))
  | box_iw (φ : HIWFormula K) : HIWRepairedProves ((φ.box.and φ.bar.iw.neg).imp φ.iw.neg)

/-- Every theorem of `HIW` is a theorem of `HIWRepaired`. -/
theorem HIWProves.toRepaired {φ : HIWFormula K} (h : HIWProves φ) : HIWRepairedProves φ := by
  induction h with
  | cpl ht => exact .cpl ht | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | k_box φ ψ => exact .k_box φ ψ | t_box φ => exact .t_box φ
  | four_box φ => exact .four_box φ | five_box φ => exact .five_box φ
  | nec_box _ ih => exact .nec_box ih | iw_iff φ => exact .iw_iff φ
  | a1 φ ψ χ => exact .a1 φ ψ χ | a2 φ => exact .a2 φ | a3 φ ψ => exact .a3 φ ψ
  | a4 φ => exact .a4 φ | a5 φ => exact .a5 φ | a6 φ ψ => exact .a6 φ ψ
  | a7 hsub => exact .a7 hsub | nec_iw _ ih => exact .nec_iw ih | re_iw _ ih => exact .re_iw ih

open HIWFormula in
/-- Soundness of `HIWRepaired` in every topic-sensitive model. -/
theorem HIWRepairedProves.validInModel {W : Type w} {T : Type t} [SemilatticeSup T]
    (M : TopicSensitiveModel K W T) {φ : HIWFormula K} (h : HIWRepairedProves φ) :
    φ.ValidInModel M := by
  induction h with
  | cpl ht => exact ht.validInModel M
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | k_box => intro w; simp only [satisfies_imp, satisfies_box]; tauto
  | t_box => intro w; simp only [satisfies_imp, satisfies_box]; exact (· w)
  | four_box => intro w; simp only [satisfies_imp, satisfies_box]; exact fun h _ _ ↦ h _
  | five_box =>
    intro w; simp only [satisfies_imp, satisfies_neg, satisfies_box]; exact fun h _ ↦ h
  | nec_box _ ih => intro _ _; exact ih _
  | iw_iff =>
    intro w; simp only [satisfies_iff, satisfies_iw, topic_neg, satisfies_neg, not_not, and_comm]
  | a1 =>
    intro w
    rw [satisfies_imp, satisfies_and, satisfies_and, satisfies_or, satisfies_neg_iw_iff,
      satisfies_neg_iw_bar_iff, satisfies_neg_iw_bar_iff, satisfies_neg_iw_iff,
      satisfies_neg_iw_iff]
    simp only [topic_imp, topic_neg, satisfies_imp, satisfies_neg]
    rintro ⟨⟨⟨htφ, h⟩, htψ⟩, htχ⟩; rcases h with h | h
    · exact Or.inr ⟨sup_le htφ htχ, Or.inl fun w' hw' hnf ↦ absurd (h w' hw') hnf⟩
    · exact Or.inl ⟨sup_le htφ htψ, Or.inl fun w' hw' hf ↦ absurd hf (h w' hw')⟩
  | a2 =>
    intro w; rw [satisfies_imp, satisfies_neg_iw_bar_iff, satisfies_neg_iw_iff]
    simp only [topic_or, topic_neg, sup_idem, satisfies_or, satisfies_neg]
    exact fun ht ↦ ⟨ht, Or.inl fun _ _ ↦ Classical.em _⟩
  | a3 =>
    intro w; simp only [satisfies_imp, satisfies_and, satisfies_neg_iw_iff, topic_and]
    rintro ⟨⟨htφ, hφ⟩, ⟨htψ, hψ⟩⟩; refine ⟨sup_le htφ htψ, ?_⟩
    rcases hφ with hφ | hφ <;> rcases hψ with hψ | hψ
    · exact Or.inl fun w' hw' ↦ ⟨hφ w' hw', hψ w' hw'⟩
    · exact Or.inr fun w' hw' h ↦ hψ w' hw' h.2
    · exact Or.inr fun w' hw' h ↦ hφ w' hw' h.1
    · exact Or.inr fun w' hw' h ↦ hφ w' hw' h.1
  | a4 =>
    intro w; simp only [satisfies_imp, satisfies_box, satisfies_neg_iw_bar_iff]
    exact fun ht _ ↦ ht
  | a5 => intro w; rw [satisfies_imp, satisfies_iw_bar_iff, satisfies_iw]; exact Or.inl
  | a6 =>
    intro w
    rw [satisfies_imp, satisfies_and, satisfies_and, satisfies_neg_iw_iff,
      satisfies_neg_iw_iff, satisfies_neg_iw_iff, satisfies_neg_iw_iff]
    simp only [topic_imp, topic_neg, satisfies_imp, satisfies_neg]
    rintro ⟨⟨⟨ht1, h1⟩, ⟨_, hφ⟩⟩, ⟨_, h2⟩⟩; refine ⟨le_trans le_sup_right ht1, ?_⟩
    by_contra hnot; simp only [not_or] at hnot; push Not at hnot
    obtain ⟨⟨w₁, hw₁, hnψ₁⟩, ⟨w₂, hw₂, hψ₂⟩⟩ := hnot
    rcases hφ with hallφ | hnoneφ
    · rcases h1 with h | h
      · exact h w₂ hw₂ (hallφ w₂ hw₂) hψ₂
      · exact h w₁ hw₁ fun _ ↦ hnψ₁
    · rcases h2 with h | h
      · exact hnoneφ w₂ hw₂ (h w₂ hw₂ hψ₂)
      · exact h w₁ hw₁ (absurd · hnψ₁)
  | a7 hsub =>
    intro w; simp only [satisfies_imp, satisfies_neg_iw_bar_iff]
    exact fun ht ↦ le_trans (topic_le_of_varSet_subset hsub) ht
  | nec_iw _ ih =>
    intro w; rw [satisfies_imp, satisfies_neg_iw_bar_iff, satisfies_neg_iw_iff]
    exact fun ht ↦ ⟨ht, Or.inl fun w' _ ↦ ih w'⟩
  | @re_iw φ ψ _ ih =>
    intro w
    rw [satisfies_imp, satisfies_and, satisfies_neg_iw_bar_iff, satisfies_neg_iw_bar_iff,
      satisfies_iff, satisfies_neg_iw_iff, satisfies_neg_iw_iff]
    rintro ⟨htφ, htψ⟩
    have e : ∀ u, φ.Satisfies M u ↔ ψ.Satisfies M u := fun u ↦ satisfies_iff.mp (ih u)
    refine ⟨fun ⟨_, h⟩ ↦ ⟨htψ, h.elim (fun h ↦ Or.inl fun u hu ↦ (e u).mp (h u hu))
      fun h ↦ Or.inr fun u hu hψ ↦ h u hu ((e u).mpr hψ)⟩,
      fun ⟨_, h⟩ ↦ ⟨htφ, h.elim (fun h ↦ Or.inl fun u hu ↦ (e u).mpr (h u hu))
        fun h ↦ Or.inr fun u hu hφ ↦ h u hu ((e u).mp hφ)⟩⟩
  | box_iw =>
    intro w; rw [satisfies_imp, satisfies_and, satisfies_box, satisfies_neg_iw_bar_iff,
      satisfies_neg_iw_iff]
    rintro ⟨hbox, ht⟩; exact ⟨ht, Or.inl fun w' _ ↦ hbox w'⟩

/-- Soundness of repaired system `HIWRepaired` with respect to universal validity. -/
theorem HIWRepairedProves.isValid {φ : HIWFormula K} (h : HIWRepairedProves φ) : φ.IsValid :=
  HIWFormula.isValid_iff.mpr fun _ _ _ _ M ↦ h.validInModel M

/-- Soundness of `HIW` in every topic-sensitive model. -/
theorem HIWProves.validInModel {W : Type w} {T : Type t} [SemilatticeSup T]
    (M : TopicSensitiveModel K W T) {φ : HIWFormula K} (h : HIWProves φ) : φ.ValidInModel M :=
  h.toRepaired.validInModel M

/-- Soundness of system `HIW` with respect to universal validity. -/
theorem HIWProves.isValid {φ : HIWFormula K} (h : HIWProves φ) : φ.IsValid :=
  h.toRepaired.isValid

end SystemHIW
end Papers.arxiv_2603_09569
