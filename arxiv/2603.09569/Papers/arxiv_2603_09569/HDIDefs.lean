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

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2603_09569.TopicModels

/-!
# Hyperintensional Disbelieving Ignorance (HDI): Language, Semantics, and Soundness

This module formalizes the syntax (`HDIFormula`), topic-sensitive semantics (`Satisfies`,
`ValidInModel`, `ValidInClass`, `IsValid`), William III benchmark (`williamHDIModel`), Hilbert
calculus (`HDIProves`), repaired calculus (`HDIRepairedProves`), and soundness theorems for `HDI`
from Section 3.3 and Appendix C.1 of Ekaterina Kubyshkina and Mattia Petrolo, *Ignorance with(out)
Grasping* (`arXiv:2603.09569v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_09569.HDIFormula`, `HDIFormula.topic`, `HDIFormula.bar`,
  `HDIFormula.evalBool`, `HDIFormula.IsPropTautology`, `HDIFormula.Satisfies`,
  `HDIFormula.ValidInModel`, `HDIFormula.ValidInClass`, `HDIFormula.IsValid`.
- `Papers.arxiv_2603_09569.williamHDIModel`, `exists_williamHDI_witness`.
- `Papers.arxiv_2603_09569.HDIProves`, `HDIRepairedProves`, `HDIProves.toRepaired`,
  `HDIRepairedProves.validInModel`, `HDIRepairedProves.isValid`, `HDIProves.validInModel`,
  `HDIProves.isValid`.

## Source correspondence

- `Ignorance_without_grasping.tex` (Section 3.3, lines 529–622,
  and Appendix C.1, lines 1345–1374): `HDIFormula`, `Satisfies`, `HDIProves`,
  `HDIProves.validInModel`, `HDIProves.isValid`, `williamHDIModel`, `exists_williamHDI_witness`.

## Formalization Notes

See `README.md#formalization-notes` for completeness errata motivating `HDIRepairedProves`.
-/

public section

namespace Papers.arxiv_2603_09569

section HDILanguage

universe u t w

/-- Formulas of the hyperintensional disbelieving-ignorance language $\mathcal{L}_{I^d, G}$
over propositional variables `K`. -/
inductive HDIFormula (K : Type u) : Type u
  /-- Propositional variable $p$. -/ | var (p : K) : HDIFormula K
  /-- Classical negation $\neg \varphi$. -/ | neg (φ : HDIFormula K) : HDIFormula K
  /-- Conjunction $\varphi \wedge \psi$. -/ | and (φ ψ : HDIFormula K) : HDIFormula K
  /-- Disbelieving ignorance $I^d \varphi$. -/ | ignd (φ : HDIFormula K) : HDIFormula K
  /-- Topic grasping $G \varphi$. -/ | grasp (φ : HDIFormula K) : HDIFormula K
  /-- Global modality $\Box \varphi$. -/ | box (φ : HDIFormula K) : HDIFormula K

namespace HDIFormula

/-- Default formula `var default` when `K` is inhabited. -/
instance instInhabited {K : Type u} [Inhabited K] : Inhabited (HDIFormula K) := ⟨var default⟩

/-- When `K` is nonempty, `HDIFormula K` is nontrivial (`var p ≠ neg (var p)`). -/
instance instNontrivial {K : Type u} [Nonempty K] : Nontrivial (HDIFormula K) :=
  let ⟨p⟩ := ‹Nonempty K›; ⟨⟨var p, (var p).neg, by rintro ⟨⟩⟩⟩

variable {K : Type u}

/-- Derived disjunction $\varphi \vee \psi := \neg(\neg \varphi \wedge \neg \psi)$. -/
def or (φ ψ : HDIFormula K) : HDIFormula K := (φ.neg.and ψ.neg).neg
lemma or_def (φ ψ : HDIFormula K) : φ.or ψ = (φ.neg.and ψ.neg).neg := by rfl

/-- Derived material implication $\varphi \to \psi := \neg(\varphi \wedge \neg \psi)$. -/
def imp (φ ψ : HDIFormula K) : HDIFormula K := (φ.and ψ.neg).neg
lemma imp_def (φ ψ : HDIFormula K) : φ.imp ψ = (φ.and ψ.neg).neg := by rfl

/-- Derived biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \wedge
(\psi \to \varphi)$. -/
def iff (φ ψ : HDIFormula K) : HDIFormula K := (φ.imp ψ).and (ψ.imp φ)
lemma iff_def (φ ψ : HDIFormula K) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- List of propositional variable occurrences in `φ : HDIFormula K`. -/
def varList : HDIFormula K → List K
  | .var p => [p] | .neg φ => φ.varList | .and φ ψ => φ.varList ++ ψ.varList
  | .ignd φ => φ.varList | .grasp φ => φ.varList | .box φ => φ.varList
lemma varList_def (φ : HDIFormula K) : φ.varList = match φ with
    | .var p => [p] | .neg ψ => ψ.varList | .and ψ χ => ψ.varList ++ χ.varList
    | .ignd ψ => ψ.varList | .grasp ψ => ψ.varList | .box ψ => ψ.varList := by
  cases φ <;> rfl
@[simp, grind =] theorem varList_var (p : K) : (var p).varList = [p] := by rfl
@[simp, grind =] theorem varList_neg (φ : HDIFormula K) : φ.neg.varList = φ.varList := by rfl
@[simp, grind =] theorem varList_and (φ ψ : HDIFormula K) :
    (φ.and ψ).varList = φ.varList ++ ψ.varList := by rfl
@[simp, grind =] theorem varList_ignd (φ : HDIFormula K) : φ.ignd.varList = φ.varList := by rfl
@[simp, grind =] theorem varList_grasp (φ : HDIFormula K) :
    φ.grasp.varList = φ.varList := by rfl
@[simp, grind =] theorem varList_box (φ : HDIFormula K) : φ.box.varList = φ.varList := by rfl
@[simp, grind =] theorem varList_or (φ ψ : HDIFormula K) :
    (φ.or ψ).varList = φ.varList ++ ψ.varList := by rfl
@[simp, grind =] theorem varList_imp (φ ψ : HDIFormula K) :
    (φ.imp ψ).varList = φ.varList ++ ψ.varList := by rfl
@[simp, grind =] theorem varList_iff (φ ψ : HDIFormula K) :
    (φ.iff ψ).varList = (φ.varList ++ ψ.varList) ++ (ψ.varList ++ φ.varList) := by rfl

/-- Every formula in $\mathcal{L}_{I^d, G}$ contains at least one variable occurrence. -/
theorem varList_ne_nil (φ : HDIFormula K) : φ.varList ≠ [] := by
  induction φ with
  | var => simp
  | neg _ ih | ignd _ ih | grasp _ ih | box _ ih => exact ih
  | and _ _ ih₁ _ => exact List.append_ne_nil_of_left_ne_nil ih₁ _

/-- Set of propositional variables occurring in `φ : HDIFormula K`. -/
def varSet (φ : HDIFormula K) : Set K := {p | p ∈ φ.varList}
lemma varSet_def (φ : HDIFormula K) : φ.varSet = {p | p ∈ φ.varList} := by rfl
theorem mem_varSet_iff {φ : HDIFormula K} {p : K} :
    p ∈ φ.varSet ↔ p ∈ φ.varList := by rfl

/-- Every formula in $\mathcal{L}_{I^d, G}$ has a nonempty variable set. -/
theorem varSet_nonempty (φ : HDIFormula K) : φ.varSet.Nonempty :=
  List.exists_mem_of_ne_nil _ φ.varList_ne_nil

@[simp, grind =] theorem varSet_var (p : K) :
    (var p).varSet = {p} := by ext; simp [varSet_def]
@[simp, grind =] theorem varSet_neg (φ : HDIFormula K) : φ.neg.varSet = φ.varSet := by rfl
@[simp, grind =] theorem varSet_and (φ ψ : HDIFormula K) :
    (φ.and ψ).varSet = φ.varSet ∪ ψ.varSet := by ext; simp [varSet_def]
@[simp, grind =] theorem varSet_or (φ ψ : HDIFormula K) :
    (φ.or ψ).varSet = φ.varSet ∪ ψ.varSet := by simp [or_def]
@[simp, grind =] theorem varSet_imp (φ ψ : HDIFormula K) :
    (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := by simp [imp_def]
@[simp, grind =] theorem varSet_iff (φ ψ : HDIFormula K) :
    (φ.iff ψ).varSet = φ.varSet ∪ ψ.varSet := by
  ext; simp only [iff_def, varSet_and, varSet_imp, Set.mem_union]; tauto
@[simp, grind =] theorem varSet_ignd (φ : HDIFormula K) : φ.ignd.varSet = φ.varSet := by rfl
@[simp, grind =] theorem varSet_grasp (φ : HDIFormula K) : φ.grasp.varSet = φ.varSet := by rfl
@[simp, grind =] theorem varSet_box (φ : HDIFormula K) : φ.box.varSet = φ.varSet := by rfl

section Vars
variable [DecidableEq K]

/-- Finset of propositional variables occurring in `φ : HDIFormula K`. -/
def vars (φ : HDIFormula K) : Finset K := φ.varList.toFinset
lemma vars_def (φ : HDIFormula K) : φ.vars = φ.varList.toFinset := by rfl
theorem mem_vars_iff {φ : HDIFormula K} {p : K} :
    p ∈ φ.vars ↔ p ∈ φ.varList := by rw [vars_def, List.mem_toFinset]
theorem mem_vars_iff_mem_varSet {φ : HDIFormula K} {p : K} :
    p ∈ φ.vars ↔ p ∈ φ.varSet := by rw [mem_vars_iff, mem_varSet_iff]

/-- Every formula in $\mathcal{L}_{I^d, G}$ has a nonempty variable finset. -/
theorem vars_nonempty (φ : HDIFormula K) : φ.vars.Nonempty :=
  let ⟨p, hp⟩ := φ.varSet_nonempty; ⟨p, mem_vars_iff_mem_varSet.mpr hp⟩

@[simp, grind =] theorem vars_var (p : K) : (var p).vars = {p} := by simp [vars_def]
@[simp, grind =] theorem vars_neg (φ : HDIFormula K) : φ.neg.vars = φ.vars := by rfl
@[simp, grind =] theorem vars_and (φ ψ : HDIFormula K) :
    (φ.and ψ).vars = φ.vars ∪ ψ.vars := by ext; simp [vars_def]
@[simp, grind =] theorem vars_or (φ ψ : HDIFormula K) :
    (φ.or ψ).vars = φ.vars ∪ ψ.vars := by simp [or_def]
@[simp, grind =] theorem vars_imp (φ ψ : HDIFormula K) :
    (φ.imp ψ).vars = φ.vars ∪ ψ.vars := by simp [imp_def]
@[simp, grind =] theorem vars_iff (φ ψ : HDIFormula K) :
    (φ.iff ψ).vars = φ.vars ∪ ψ.vars := by
  ext; simp only [iff_def, vars_and, vars_imp, Finset.mem_union]; tauto
@[simp, grind =] theorem vars_ignd (φ : HDIFormula K) : φ.ignd.vars = φ.vars := by rfl
@[simp, grind =] theorem vars_grasp (φ : HDIFormula K) : φ.grasp.vars = φ.vars := by rfl
@[simp, grind =] theorem vars_box (φ : HDIFormula K) : φ.box.vars = φ.vars := by rfl

end Vars

section Topic
variable {T : Type t} [SemilatticeSup T]

/-- Topic extension $t(\varphi)$ of an atomic topic assignment `t : K → T` to `HDIFormula K`. -/
def topic (t : K → T) : HDIFormula K → T
  | .var p => t p | .neg φ => φ.topic t | .and φ ψ => φ.topic t ⊔ ψ.topic t
  | .ignd φ => φ.topic t | .grasp φ => φ.topic t | .box φ => φ.topic t

section
variable (t : K → T)

lemma topic_def (φ : HDIFormula K) : φ.topic t = match φ with
    | .var p => t p | .neg ψ => ψ.topic t | .and ψ χ => ψ.topic t ⊔ χ.topic t
    | .ignd ψ => ψ.topic t | .grasp ψ => ψ.topic t | .box ψ => ψ.topic t := by cases φ <;> rfl
@[simp, grind =] theorem topic_var (p : K) : (var p).topic t = t p := by rfl
@[simp, grind =] theorem topic_neg (φ : HDIFormula K) : φ.neg.topic t = φ.topic t := by rfl
@[simp, grind =] theorem topic_and (φ ψ : HDIFormula K) :
    (φ.and ψ).topic t = φ.topic t ⊔ ψ.topic t := by rfl
@[simp, grind =] theorem topic_ignd (φ : HDIFormula K) : φ.ignd.topic t = φ.topic t := by rfl
@[simp, grind =] theorem topic_grasp (φ : HDIFormula K) : φ.grasp.topic t = φ.topic t := by rfl
@[simp, grind =] theorem topic_box (φ : HDIFormula K) : φ.box.topic t = φ.topic t := by rfl
@[simp, grind =] theorem topic_or (φ ψ : HDIFormula K) :
    (φ.or ψ).topic t = φ.topic t ⊔ ψ.topic t := by rfl
@[simp, grind =] theorem topic_imp (φ ψ : HDIFormula K) :
    (φ.imp ψ).topic t = φ.topic t ⊔ ψ.topic t := by rfl
@[simp, grind =] theorem topic_iff (φ ψ : HDIFormula K) :
    (φ.iff ψ).topic t = φ.topic t ⊔ ψ.topic t := by simp [iff_def, sup_comm]

end

/-- A formula topic lies below `x` iff every variable topic in `φ.varSet` lies below `x`. -/
theorem topic_le_iff_forall_varSet {t : K → T} {φ : HDIFormula K} {x : T} :
    φ.topic t ≤ x ↔ ∀ p ∈ φ.varSet, t p ≤ x := by
  induction φ with
  | var p => simp
  | neg _ ih | ignd _ ih | grasp _ ih | box _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, or_imp, forall_and]

/-- Topic monotonicity in variable occurrences: `ψ.varSet ⊆ φ.varSet` implies
`ψ.topic t ≤ φ.topic t`. -/
theorem topic_le_of_varSet_subset {t : K → T} {φ ψ : HDIFormula K} (h : ψ.varSet ⊆ φ.varSet) :
    ψ.topic t ≤ φ.topic t :=
  topic_le_iff_forall_varSet.mpr fun p hp ↦ topic_le_iff_forall_varSet.mp le_rfl p (h hp)

/-- Agreement of `HDIFormula.topic` with the nonempty finset supremum over `φ.vars`. -/
theorem topic_eq_finset_sup' [DecidableEq K] (t : K → T) (φ : HDIFormula K) :
    φ.topic t = φ.vars.sup' φ.vars_nonempty t :=
  le_antisymm
    (topic_le_iff_forall_varSet.mpr fun _ hp ↦ Finset.le_sup' t (mem_vars_iff_mem_varSet.mpr hp))
    (Finset.sup'_le _ _ fun _ hp ↦ topic_le_iff_forall_varSet.mp le_rfl _
      (mem_vars_iff_mem_varSet.mp hp))

end Topic

/-- Atomic excluded middle tautology $p \vee \neg p$. -/
def emVar (p : K) : HDIFormula K := (var p).or (var p).neg
lemma emVar_def (p : K) : emVar p = (var p).or (var p).neg := by rfl
@[simp, grind =] theorem varSet_emVar (p : K) : (emVar p).varSet = {p} := by simp [emVar_def]
@[simp, grind =] theorem topic_emVar {T : Type t} [SemilatticeSup T] (t : K → T) (p : K) :
    (emVar p).topic t = t p := by simp [emVar_def]

/-- Right-associated conjunction of mapped formulas over a nonempty list. -/
def nonemptyConjMap {α : Type u} (f : α → HDIFormula K) : (l : List α) → l ≠ [] → HDIFormula K
  | [a], _ => f a
  | a :: b :: tl, _ => (f a).and (nonemptyConjMap f (b :: tl) (List.cons_ne_nil _ _))
lemma nonemptyConjMap_def {α : Type u} (f : α → HDIFormula K) (l : List α) (hl : l ≠ []) :
    nonemptyConjMap f l hl = match l, hl with
      | [a], _ => f a
      | a :: b :: tl, _ => (f a).and (nonemptyConjMap f (b :: tl) (List.cons_ne_nil _ _)) := by
  cases l with | nil => exact absurd rfl hl | cons _ tl => cases tl <;> rfl
@[simp, grind =] theorem nonemptyConjMap_singleton {α : Type u} (f : α → HDIFormula K) (a : α)
    (hl : [a] ≠ []) : nonemptyConjMap f [a] hl = f a := by rfl
@[simp, grind =] theorem nonemptyConjMap_cons_cons {α : Type u} (f : α → HDIFormula K)
    (a b : α) (tl : List α) (hl : a :: b :: tl ≠ []) :
    nonemptyConjMap f (a :: b :: tl) hl =
      (f a).and (nonemptyConjMap f (b :: tl) (List.cons_ne_nil b tl)) := by rfl

/-- Conjunction of a nonempty list of `HDIFormula` formulas. -/
def nonemptyConj (l : List (HDIFormula K)) (hl : l ≠ []) : HDIFormula K :=
  nonemptyConjMap id l hl
lemma nonemptyConj_def (l : List (HDIFormula K)) (hl : l ≠ []) :
    nonemptyConj l hl = nonemptyConjMap id l hl := by rfl
@[simp, grind =] theorem nonemptyConj_singleton (φ : HDIFormula K) (hl : [φ] ≠ []) :
    nonemptyConj [φ] hl = φ := by rfl
@[simp, grind =] theorem nonemptyConj_cons_cons (φ ψ : HDIFormula K) (tl : List (HDIFormula K))
    (hl : φ :: ψ :: tl ≠ []) : nonemptyConj (φ :: ψ :: tl) hl =
      φ.and (nonemptyConj (ψ :: tl) (List.cons_ne_nil ψ tl)) := by rfl

/-- Right-associated disjunction of mapped formulas over a nonempty list. -/
def nonemptyDisjMap {α : Type u} (f : α → HDIFormula K) : (l : List α) → l ≠ [] → HDIFormula K
  | [a], _ => f a
  | a :: b :: tl, _ => (f a).or (nonemptyDisjMap f (b :: tl) (List.cons_ne_nil _ _))
lemma nonemptyDisjMap_def {α : Type u} (f : α → HDIFormula K) (l : List α) (hl : l ≠ []) :
    nonemptyDisjMap f l hl = match l, hl with
      | [a], _ => f a
      | a :: b :: tl, _ => (f a).or (nonemptyDisjMap f (b :: tl) (List.cons_ne_nil _ _)) := by
  cases l with | nil => exact absurd rfl hl | cons _ tl => cases tl <;> rfl
@[simp, grind =] theorem nonemptyDisjMap_singleton {α : Type u} (f : α → HDIFormula K) (a : α)
    (hl : [a] ≠ []) : nonemptyDisjMap f [a] hl = f a := by rfl
@[simp, grind =] theorem nonemptyDisjMap_cons_cons {α : Type u} (f : α → HDIFormula K)
    (a b : α) (tl : List α) (hl : a :: b :: tl ≠ []) :
    nonemptyDisjMap f (a :: b :: tl) hl =
      (f a).or (nonemptyDisjMap f (b :: tl) (List.cons_ne_nil b tl)) := by rfl

/-- Disjunction of a nonempty list of `HDIFormula` formulas. -/
def nonemptyDisj (l : List (HDIFormula K)) (hl : l ≠ []) : HDIFormula K :=
  nonemptyDisjMap id l hl
lemma nonemptyDisj_def (l : List (HDIFormula K)) (hl : l ≠ []) :
    nonemptyDisj l hl = nonemptyDisjMap id l hl := by rfl
@[simp, grind =] theorem nonemptyDisj_singleton (φ : HDIFormula K) (hl : [φ] ≠ []) :
    nonemptyDisj [φ] hl = φ := by rfl
@[simp, grind =] theorem nonemptyDisj_cons_cons (φ ψ : HDIFormula K) (tl : List (HDIFormula K))
    (hl : φ :: ψ :: tl ≠ []) : nonemptyDisj (φ :: ψ :: tl) hl =
      φ.or (nonemptyDisj (ψ :: tl) (List.cons_ne_nil ψ tl)) := by rfl

/-- Indexed finite conjunction $\bigwedge_{j=1}^k \varphi_j$ for `k ≥ 1` (`Fin (k + 1)`). -/
def finConj : {k : ℕ} → (Fin (k + 1) → HDIFormula K) → HDIFormula K
  | 0, φ => φ 0 | _ + 1, φ => (φ 0).and (finConj fun i ↦ φ i.succ)
lemma finConj_def {k : ℕ} (φ : Fin (k + 1) → HDIFormula K) : finConj φ = match k with
    | 0 => φ 0 | _ + 1 => (φ 0).and (finConj fun i ↦ φ i.succ) := by cases k <;> rfl
@[simp, grind =] theorem finConj_zero (φ : Fin 1 → HDIFormula K) : finConj φ = φ 0 := by rfl
@[simp, grind =] theorem finConj_succ {k : ℕ} (φ : Fin (k + 2) → HDIFormula K) :
    finConj φ = (φ 0).and (finConj fun i ↦ φ i.succ) := by rfl

/-- Indexed finite disjunction $\bigvee_{j=1}^k \varphi_j$ for `k ≥ 1` (`Fin (k + 1)`). -/
def finDisj : {k : ℕ} → (Fin (k + 1) → HDIFormula K) → HDIFormula K
  | 0, φ => φ 0 | _ + 1, φ => (φ 0).or (finDisj fun i ↦ φ i.succ)
lemma finDisj_def {k : ℕ} (φ : Fin (k + 1) → HDIFormula K) : finDisj φ = match k with
    | 0 => φ 0 | _ + 1 => (φ 0).or (finDisj fun i ↦ φ i.succ) := by cases k <;> rfl
@[simp, grind =] theorem finDisj_zero (φ : Fin 1 → HDIFormula K) : finDisj φ = φ 0 := by rfl
@[simp, grind =] theorem finDisj_succ {k : ℕ} (φ : Fin (k + 2) → HDIFormula K) :
    finDisj φ = (φ 0).or (finDisj fun i ↦ φ i.succ) := by rfl

/-- Syntactic grasping witness $\bar{\varphi} := \bigwedge_{x \in \mathrm{Var}(\varphi)}
(x \vee \neg x)$. -/
def bar (φ : HDIFormula K) : HDIFormula K :=
  nonemptyConjMap emVar φ.varList φ.varList_ne_nil
lemma bar_def (φ : HDIFormula K) :
    φ.bar = nonemptyConjMap emVar φ.varList φ.varList_ne_nil := by rfl
@[simp, grind =] theorem bar_var (p : K) : (var p).bar = (var p).or (var p).neg := by rfl
private lemma mem_varList_nonemptyConjMap_emVar (l : List K) (hl : l ≠ []) (p : K) :
    p ∈ (nonemptyConjMap emVar l hl).varList ↔ p ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a tl ih =>
    cases tl with
    | nil => simp [emVar_def]
    | cons b tl' => simp [ih (List.cons_ne_nil b tl'), emVar_def]
@[simp, grind =] theorem varSet_bar (φ : HDIFormula K) : φ.bar.varSet = φ.varSet := by
  ext p; rw [mem_varSet_iff, mem_varSet_iff, bar_def]
  exact mem_varList_nonemptyConjMap_emVar φ.varList φ.varList_ne_nil p
@[simp, grind =] theorem topic_bar {T : Type t} [SemilatticeSup T] (t : K → T)
    (φ : HDIFormula K) : φ.bar.topic t = φ.topic t :=
  le_antisymm (topic_le_of_varSet_subset φ.varSet_bar.subset)
    (topic_le_of_varSet_subset φ.varSet_bar.superset)

/-- Classical Boolean truth evaluation of an `HDIFormula K` relative to `ν` on atomic and modal
subformulas. -/
def evalBool (ν : HDIFormula K → Bool) : HDIFormula K → Bool
  | .var p => ν (.var p) | .neg φ => !(φ.evalBool ν)
  | .and φ ψ => (φ.evalBool ν) && (ψ.evalBool ν)
  | .ignd φ => ν (.ignd φ) | .grasp φ => ν (.grasp φ) | .box φ => ν (.box φ)

section EvalBool
variable (ν : HDIFormula K → Bool)
lemma evalBool_def (φ : HDIFormula K) : φ.evalBool ν = match φ with
    | .var p => ν (.var p) | .neg ψ => !(ψ.evalBool ν)
    | .and ψ χ => (ψ.evalBool ν) && (χ.evalBool ν)
    | .ignd ψ => ν (.ignd ψ) | .grasp ψ => ν (.grasp ψ) | .box ψ => ν (.box ψ) := by
  cases φ <;> rfl
@[simp, grind =] theorem evalBool_var (p : K) : (var p).evalBool ν = ν (.var p) := by rfl
@[simp, grind =] theorem evalBool_neg (φ : HDIFormula K) :
    φ.neg.evalBool ν = !(φ.evalBool ν) := by rfl
@[simp, grind =] theorem evalBool_and (φ ψ : HDIFormula K) :
    (φ.and ψ).evalBool ν = (φ.evalBool ν && ψ.evalBool ν) := by rfl
@[simp, grind =] theorem evalBool_or (φ ψ : HDIFormula K) :
    (φ.or ψ).evalBool ν = (φ.evalBool ν || ψ.evalBool ν) := by
  rw [or_def, evalBool_neg, evalBool_and, evalBool_neg, evalBool_neg]
  cases φ.evalBool ν <;> cases ψ.evalBool ν <;> rfl
@[simp, grind =] theorem evalBool_imp (φ ψ : HDIFormula K) :
    (φ.imp ψ).evalBool ν = (!(φ.evalBool ν) || ψ.evalBool ν) := by
  rw [imp_def, evalBool_neg, evalBool_and, evalBool_neg]
  cases φ.evalBool ν <;> cases ψ.evalBool ν <;> rfl
@[simp, grind =] theorem evalBool_iff (φ ψ : HDIFormula K) :
    (φ.iff ψ).evalBool ν = (φ.evalBool ν == ψ.evalBool ν) := by
  rw [iff_def, evalBool_and, evalBool_imp, evalBool_imp]
  cases φ.evalBool ν <;> cases ψ.evalBool ν <;> rfl
@[simp, grind =] theorem evalBool_ignd (φ : HDIFormula K) :
    φ.ignd.evalBool ν = ν (.ignd φ) := by rfl
@[simp, grind =] theorem evalBool_grasp (φ : HDIFormula K) :
    φ.grasp.evalBool ν = ν (.grasp φ) := by rfl
@[simp, grind =] theorem evalBool_box (φ : HDIFormula K) : φ.box.evalBool ν = ν (.box φ) := by rfl
@[simp, grind =] theorem evalBool_emVar (p : K) : (emVar p).evalBool ν = true := by
  rw [emVar_def, evalBool_or, evalBool_neg]; cases (var p).evalBool ν <;> rfl
end EvalBool

/-- Classical propositional tautology predicate over atomic and modal subformulas of
`HDIFormula K`. -/
def IsPropTautology (φ : HDIFormula K) : Prop :=
  ∀ ν : HDIFormula K → Bool, φ.evalBool ν = true
lemma isPropTautology_def (φ : HDIFormula K) :
    φ.IsPropTautology = (∀ ν : HDIFormula K → Bool, φ.evalBool ν = true) := by rfl
@[simp, grind =] theorem isPropTautology_iff {φ : HDIFormula K} :
    φ.IsPropTautology ↔ ∀ ν : HDIFormula K → Bool, φ.evalBool ν = true := by rfl

section Semantics
variable {W : Type w} {T : Type t} [SemilatticeSup T]

/-- Tarskian satisfaction $(M, w) \models \varphi$ for `HDIFormula` on a topic-sensitive model. -/
def Satisfies (M : TopicSensitiveModel K W T) (w : W) : HDIFormula K → Prop
  | .var p => w ∈ M.val p | .neg φ => ¬ φ.Satisfies M w
  | .and φ ψ => φ.Satisfies M w ∧ ψ.Satisfies M w | .box φ => ∀ w' : W, φ.Satisfies M w'
  | .ignd φ => φ.topic M.topic.topicAssign ≤ M.topic.grasped ∧ φ.Satisfies M w ∧
      ∀ w' : W, w' ≠ w → (w, w') ∈ M.rel → ¬ φ.Satisfies M w'
  | .grasp φ => φ.topic M.topic.topicAssign ≤ M.topic.grasped
lemma satisfies_def (M : TopicSensitiveModel K W T) (w : W) (φ : HDIFormula K) :
    φ.Satisfies M w = match φ with
      | .var p => w ∈ M.val p | .neg ψ => ¬ ψ.Satisfies M w
      | .and ψ χ => ψ.Satisfies M w ∧ χ.Satisfies M w | .box ψ => ∀ w' : W, ψ.Satisfies M w'
      | .ignd ψ => ψ.topic M.topic.topicAssign ≤ M.topic.grasped ∧ ψ.Satisfies M w ∧
          ∀ w' : W, w' ≠ w → (w, w') ∈ M.rel → ¬ ψ.Satisfies M w'
      | .grasp ψ => ψ.topic M.topic.topicAssign ≤ M.topic.grasped := by cases φ <;> rfl

section
variable {M : TopicSensitiveModel K W T} {w : W}
@[simp, grind =] theorem satisfies_var {p : K} : (var p).Satisfies M w ↔ w ∈ M.val p := by rfl
@[simp, grind =] theorem satisfies_neg {φ : HDIFormula K} :
    φ.neg.Satisfies M w ↔ ¬ φ.Satisfies M w := by rfl
@[simp, grind =] theorem satisfies_and {φ ψ : HDIFormula K} :
    (φ.and ψ).Satisfies M w ↔ φ.Satisfies M w ∧ ψ.Satisfies M w := by rfl
@[simp, grind =] theorem satisfies_or {φ ψ : HDIFormula K} :
    (φ.or ψ).Satisfies M w ↔ φ.Satisfies M w ∨ ψ.Satisfies M w := by
  simp only [or_def, satisfies_neg, satisfies_and]; tauto
@[simp, grind =] theorem satisfies_imp {φ ψ : HDIFormula K} :
    (φ.imp ψ).Satisfies M w ↔ (φ.Satisfies M w → ψ.Satisfies M w) := by
  simp only [imp_def, satisfies_neg, satisfies_and]; tauto
@[simp, grind =] theorem satisfies_iff {φ ψ : HDIFormula K} :
    (φ.iff ψ).Satisfies M w ↔ (φ.Satisfies M w ↔ ψ.Satisfies M w) := by
  simp only [iff_def, satisfies_and, satisfies_imp]; tauto
@[simp, grind =] theorem satisfies_box {φ : HDIFormula K} :
    φ.box.Satisfies M w ↔ ∀ w' : W, φ.Satisfies M w' := by rfl
@[simp, grind =] theorem satisfies_ignd {φ : HDIFormula K} :
    φ.ignd.Satisfies M w ↔ φ.topic M.topic.topicAssign ≤ M.topic.grasped ∧ φ.Satisfies M w ∧
      ∀ w' : W, w' ≠ w → (w, w') ∈ M.rel → ¬ φ.Satisfies M w' := by rfl
@[simp, grind =] theorem satisfies_grasp {φ : HDIFormula K} :
    φ.grasp.Satisfies M w ↔ φ.topic M.topic.topicAssign ≤ M.topic.grasped := by rfl
@[simp] theorem satisfies_emVar {p : K} : (emVar p).Satisfies M w := by
  simp [emVar_def, Classical.em]
@[simp, grind =] theorem satisfies_nonemptyConjMap {α : Type u} (f : α → HDIFormula K)
    (l : List α) (hl : l ≠ []) :
    (nonemptyConjMap f l hl).Satisfies M w ↔ ∀ a ∈ l, (f a).Satisfies M w := by
  induction l with | nil => exact absurd rfl hl | cons a tl ih =>
    cases tl with | nil => simp | cons b tl' => simp [ih (List.cons_ne_nil b tl')]
@[simp, grind =] theorem satisfies_nonemptyConj (l : List (HDIFormula K)) (hl : l ≠ []) :
    (nonemptyConj l hl).Satisfies M w ↔ ∀ φ ∈ l, φ.Satisfies M w :=
  satisfies_nonemptyConjMap id l hl
@[simp, grind =] theorem satisfies_nonemptyDisjMap {α : Type u} (f : α → HDIFormula K)
    (l : List α) (hl : l ≠ []) :
    (nonemptyDisjMap f l hl).Satisfies M w ↔ ∃ a ∈ l, (f a).Satisfies M w := by
  induction l with | nil => exact absurd rfl hl | cons a tl ih =>
    cases tl with | nil => simp | cons b tl' => simp [ih (List.cons_ne_nil b tl')]
@[simp, grind =] theorem satisfies_nonemptyDisj (l : List (HDIFormula K)) (hl : l ≠ []) :
    (nonemptyDisj l hl).Satisfies M w ↔ ∃ φ ∈ l, φ.Satisfies M w :=
  satisfies_nonemptyDisjMap id l hl
@[simp, grind =] theorem satisfies_finConj {k : ℕ} {φ : Fin (k + 1) → HDIFormula K} :
    (finConj φ).Satisfies M w ↔ ∀ i : Fin (k + 1), (φ i).Satisfies M w := by
  induction k with | zero => simp | succ k ih => simp [Fin.forall_fin_succ, ih]
@[simp, grind =] theorem satisfies_finDisj {k : ℕ} {φ : Fin (k + 1) → HDIFormula K} :
    (finDisj φ).Satisfies M w ↔ ∃ i : Fin (k + 1), (φ i).Satisfies M w := by
  induction k with | zero => simp | succ k ih => simp [Fin.exists_fin_succ, ih]
end

/-- Every world of every topic-sensitive model satisfies the grasping tautology `φ.bar`. -/
theorem satisfies_bar (M : TopicSensitiveModel K W T) (w : W) (φ : HDIFormula K) :
    φ.bar.Satisfies M w := by simp [bar_def]

/-- Boolean evaluation at the satisfaction indicator coincides with `HDIFormula.Satisfies`. -/
theorem evalBool_decide_iff_satisfies (M : TopicSensitiveModel K W T) (w : W)
    (φ : HDIFormula K) :
    φ.evalBool (fun ψ ↦ by classical exact decide (ψ.Satisfies M w)) = true ↔
      φ.Satisfies M w := by
  classical
  induction φ with
  | var p | ignd ψ | grasp ψ | box ψ => simp
  | neg ψ ih => simp [Bool.eq_false_iff, ih]
  | and ψ χ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Validity of `φ : HDIFormula K` in a topic-sensitive model `M`: `∀ w, φ.Satisfies M w`. -/
def ValidInModel (M : TopicSensitiveModel K W T) (φ : HDIFormula K) : Prop :=
  ∀ w : W, φ.Satisfies M w
lemma validInModel_def (M : TopicSensitiveModel K W T) (φ : HDIFormula K) :
    φ.ValidInModel M = ∀ w : W, φ.Satisfies M w := by rfl
@[simp, grind =] theorem validInModel_iff {M : TopicSensitiveModel K W T} {φ : HDIFormula K} :
    φ.ValidInModel M ↔ ∀ w : W, φ.Satisfies M w := by rfl

/-- Modus ponens for `HDIFormula.ValidInModel`. -/
theorem ValidInModel.mp {M : TopicSensitiveModel K W T} {φ ψ : HDIFormula K}
    (himp : (φ.imp ψ).ValidInModel M) (hφ : φ.ValidInModel M) : ψ.ValidInModel M :=
  validInModel_iff.mpr fun w ↦
    satisfies_imp.mp (validInModel_iff.mp himp w) (validInModel_iff.mp hφ w)

/-- Every classical propositional tautology in `HDIFormula K` holds in every topic-sensitive
model. -/
theorem IsPropTautology.validInModel (M : TopicSensitiveModel K W T) {φ : HDIFormula K}
    (h : φ.IsPropTautology) : φ.ValidInModel M := by
  intro w; rw [← evalBool_decide_iff_satisfies M w φ]; exact isPropTautology_iff.mp h _

end Semantics

/-- Validity of `φ : HDIFormula K` in a class `C` of topic-sensitive models with nonempty
world carriers. -/
def ValidInClass
    (C : ∀ ⦃W : Type w⦄ ⦃T : Type t⦄ [SemilatticeSup T], TopicSensitiveModel K W T → Prop)
    (φ : HDIFormula K) : Prop :=
  ∀ ⦃W : Type w⦄ [Nonempty W] ⦃T : Type t⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
    C M → φ.ValidInModel M
lemma validInClass_def
    (C : ∀ ⦃W : Type w⦄ ⦃T : Type t⦄ [SemilatticeSup T], TopicSensitiveModel K W T → Prop)
    (φ : HDIFormula K) :
    φ.ValidInClass C =
      ∀ ⦃W : Type w⦄ [Nonempty W] ⦃T : Type t⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
        C M → φ.ValidInModel M := by rfl
@[simp, grind =] theorem validInClass_iff
    {C : ∀ ⦃W : Type w⦄ ⦃T : Type t⦄ [SemilatticeSup T], TopicSensitiveModel K W T → Prop}
    {φ : HDIFormula K} :
    φ.ValidInClass C ↔
      ∀ ⦃W : Type w⦄ [Nonempty W] ⦃T : Type t⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
        C M → φ.ValidInModel M := by rfl

/-- Universal validity of `φ : HDIFormula K` across all topic-sensitive models in universe `u`
with nonempty worlds. -/
def IsValid (φ : HDIFormula K) : Prop :=
  ∀ ⦃W : Type u⦄ [Nonempty W] ⦃T : Type u⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
    φ.ValidInModel M
lemma isValid_def (φ : HDIFormula K) :
    φ.IsValid =
      ∀ ⦃W : Type u⦄ [Nonempty W] ⦃T : Type u⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
        φ.ValidInModel M := by rfl
@[simp, grind =] theorem isValid_iff {φ : HDIFormula K} :
    φ.IsValid ↔
      ∀ ⦃W : Type u⦄ [Nonempty W] ⦃T : Type u⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
        φ.ValidInModel M := by rfl

end HDIFormula

end HDILanguage

section WilliamModels

universe u
/-- William III two-world, two-topic benchmark model for $\mathtt{HDI}$ where `p` and `q` hold
only at `false`, `R = {(false, true)}`, `p` is grasped, and any `q ≠ p` is ungrasped. -/
noncomputable def williamHDIModel {K : Type u} (p : K) : TopicSensitiveModel K Bool Bool where
  rel := {(false, true)}
  val _ := {false}
  topic := TopicModel.ofGraspedSet {p}
lemma williamHDIModel_def {K : Type u} (p : K) :
    williamHDIModel p = ⟨{(false, true)}, fun _ ↦ {false}, TopicModel.ofGraspedSet {p}⟩ := by rfl
@[simp, grind =] theorem williamHDIModel_rel {K : Type u} (p : K) :
    (williamHDIModel p).rel = {(false, true)} := by rfl
theorem williamHDIModel_val {K : Type u} (p : K) :
    (williamHDIModel p).val = fun _ ↦ {false} := by rfl
@[simp, grind =] theorem williamHDIModel_val_apply {K : Type u} (p q : K) :
    (williamHDIModel p).val q = {false} := by rfl
@[simp, grind =] theorem williamHDIModel_topic {K : Type u} (p : K) :
    (williamHDIModel p).topic = TopicModel.ofGraspedSet {p} := by rfl
/-- In `williamHDIModel p`, $p \leftrightarrow (p \wedge (q \vee \neg q))$ is valid. -/
theorem williamHDIModel_validInModel_equiv {K : Type u} (p q : K) :
    ((HDIFormula.var p).iff
      ((HDIFormula.var p).and ((HDIFormula.var q).or (HDIFormula.var q).neg))).ValidInModel
        (williamHDIModel p) := by intro w; simp
/-- In `williamHDIModel p` at `w = false`, the agent is disbelievingly ignorant of `p`. -/
theorem williamHDIModel_satisfies_ignd_var {K : Type u} (p : K) :
    (HDIFormula.var p).ignd.Satisfies (williamHDIModel p) false := by simp

/-- In `williamHDIModel p` at `w = false`, for any `q ≠ p`, the agent is not disbelievingly
ignorant of $p \wedge (q \vee \neg q)$. -/
theorem williamHDIModel_satisfies_neg_ignd_conj {K : Type u} {p q : K} (hpq : p ≠ q) :
    ((HDIFormula.var p).and ((HDIFormula.var q).or (HDIFormula.var q).neg)).ignd.neg.Satisfies
      (williamHDIModel p) false := by
  simp [TopicModel.ofGraspedSet_grasped,
    TopicModel.ofGraspedSet_topicAssign_eq_true (show q ∉ ({p} : Set K) from hpq.symm)]

/-- Over any nontrivial variable type `K`, there exist distinct atoms `p ≠ q` and a
topic-sensitive model separating $I^d p$ from $I^d (p \wedge (q \vee \neg q))$ despite the
validity of $p \leftrightarrow (p \wedge (q \vee \neg q))$. -/
theorem exists_williamHDI_witness {K : Type u} [Nontrivial K] :
    ∃ (p q : K) (_ : p ≠ q) (M : TopicSensitiveModel K Bool Bool) (w : Bool),
      ((HDIFormula.var p).iff
        ((HDIFormula.var p).and ((HDIFormula.var q).or (HDIFormula.var q).neg))).ValidInModel M ∧
      (HDIFormula.var p).ignd.Satisfies M w ∧
      ((HDIFormula.var p).and
        ((HDIFormula.var q).or (HDIFormula.var q).neg)).ignd.neg.Satisfies M w :=
  let ⟨p, q, hpq⟩ := exists_pair_ne K
  ⟨p, q, hpq, williamHDIModel p, false, williamHDIModel_validInModel_equiv p q,
    williamHDIModel_satisfies_ignd_var p, williamHDIModel_satisfies_neg_ignd_conj hpq⟩

end WilliamModels

section HDIProofSystem

universe u t w
variable {K : Type u}

/-- Hilbert-style axiomatization `HDI` for hyperintensional disbelieving ignorance over
`HDIFormula K`. -/
inductive HDIProves {K : Type u} : HDIFormula K → Prop
  /-- Classical propositional tautologies (`CPL`). -/
  | cpl {φ : HDIFormula K} : φ.IsPropTautology → HDIProves φ
  /-- Modus ponens (`MP`). -/
  | mp {φ ψ : HDIFormula K} : HDIProves (φ.imp ψ) → HDIProves φ → HDIProves ψ
  /-- Distribution axiom `K_□`. -/
  | k_box (φ ψ : HDIFormula K) : HDIProves ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Truth axiom `T_□`. -/ | t_box (φ : HDIFormula K) : HDIProves (φ.box.imp φ)
  /-- Positive introspection `4_□`. -/
  | four_box (φ : HDIFormula K) : HDIProves (φ.box.imp φ.box.box)
  /-- Negative introspection `5_□`. -/
  | five_box (φ : HDIFormula K) : HDIProves (φ.box.neg.imp φ.box.neg.box)
  /-- Necessitation rule `NEC_□`. -/ | nec_box {φ : HDIFormula K} : HDIProves φ → HDIProves φ.box
  /-- Axiom `G1`. -/ | g1 (φ : HDIFormula K) : HDIProves (φ.grasp.iff φ.neg.grasp)
  /-- Axiom `G2`. -/ | g2 (φ : HDIFormula K) : HDIProves (φ.grasp.iff φ.ignd.grasp)
  /-- Axiom `G3`. -/ | g3 (φ : HDIFormula K) : HDIProves (φ.grasp.iff φ.box.grasp)
  /-- Axiom `G4`. -/
  | g4 (φ ψ : HDIFormula K) : HDIProves ((φ.grasp.and ψ.grasp).iff (φ.and ψ).grasp)
  /-- Axiom `G5`. -/ | g5 (φ : HDIFormula K) : HDIProves (φ.grasp.imp φ.grasp.box)
  /-- Rule `HIR`: from $\vdash \varphi \to \psi$ infer
  $\vdash \varphi \to (I^d\psi \to (G\varphi \to I^d\varphi))$. -/
  | hir {φ ψ : HDIFormula K} :
      HDIProves (φ.imp ψ) → HDIProves (φ.imp (ψ.ignd.imp (φ.grasp.imp φ.ignd)))
  /-- Axiom `A1`. -/ | a1 (φ : HDIFormula K) : HDIProves (φ.ignd.imp φ)
  /-- Axiom `A2`. -/
  | a2 (φ ψ : HDIFormula K) : HDIProves ((φ.ignd.and ψ.ignd).imp (φ.or ψ).ignd)
  /-- Axiom `A3`. -/ | a3 (φ : HDIFormula K) : HDIProves (φ.ignd.imp φ.grasp)

/-- Repaired Hilbert-style calculus for `HDI`, extending `HDIProves` with `G6`
($G\varphi \leftrightarrow G(G\varphi)$) and `Box-HIR`
($\Box(\varphi \to \psi) \to (\varphi \to (I^d\psi \to (G\varphi \to I^d\varphi)))$). -/
inductive HDIRepairedProves {K : Type u} : HDIFormula K → Prop
  /-- Classical propositional tautologies (`CPL`). -/
  | cpl {φ : HDIFormula K} : φ.IsPropTautology → HDIRepairedProves φ
  /-- Modus ponens (`MP`). -/
  | mp {φ ψ : HDIFormula K} :
      HDIRepairedProves (φ.imp ψ) → HDIRepairedProves φ → HDIRepairedProves ψ
  /-- Distribution axiom `K_□`. -/
  | k_box (φ ψ : HDIFormula K) : HDIRepairedProves ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Truth axiom `T_□`. -/ | t_box (φ : HDIFormula K) : HDIRepairedProves (φ.box.imp φ)
  /-- Positive introspection `4_□`. -/
  | four_box (φ : HDIFormula K) : HDIRepairedProves (φ.box.imp φ.box.box)
  /-- Negative introspection `5_□`. -/
  | five_box (φ : HDIFormula K) : HDIRepairedProves (φ.box.neg.imp φ.box.neg.box)
  /-- Necessitation rule `NEC_□`. -/
  | nec_box {φ : HDIFormula K} : HDIRepairedProves φ → HDIRepairedProves φ.box
  /-- Axiom `G1`. -/ | g1 (φ : HDIFormula K) : HDIRepairedProves (φ.grasp.iff φ.neg.grasp)
  /-- Axiom `G2`. -/ | g2 (φ : HDIFormula K) : HDIRepairedProves (φ.grasp.iff φ.ignd.grasp)
  /-- Axiom `G3`. -/ | g3 (φ : HDIFormula K) : HDIRepairedProves (φ.grasp.iff φ.box.grasp)
  /-- Axiom `G4`. -/
  | g4 (φ ψ : HDIFormula K) : HDIRepairedProves ((φ.grasp.and ψ.grasp).iff (φ.and ψ).grasp)
  /-- Axiom `G5`. -/ | g5 (φ : HDIFormula K) : HDIRepairedProves (φ.grasp.imp φ.grasp.box)
  /-- Rule `HIR`: from $\vdash \varphi \to \psi$ infer
  $\vdash \varphi \to (I^d\psi \to (G\varphi \to I^d\varphi))$. -/
  | hir {φ ψ : HDIFormula K} :
      HDIRepairedProves (φ.imp ψ) →
        HDIRepairedProves (φ.imp (ψ.ignd.imp (φ.grasp.imp φ.ignd)))
  /-- Axiom `A1`. -/ | a1 (φ : HDIFormula K) : HDIRepairedProves (φ.ignd.imp φ)
  /-- Axiom `A2`. -/
  | a2 (φ ψ : HDIFormula K) : HDIRepairedProves ((φ.ignd.and ψ.ignd).imp (φ.or ψ).ignd)
  /-- Axiom `A3`. -/ | a3 (φ : HDIFormula K) : HDIRepairedProves (φ.ignd.imp φ.grasp)
  /-- Axiom `G6`. -/ | g6 (φ : HDIFormula K) : HDIRepairedProves (φ.grasp.iff φ.grasp.grasp)
  /-- Axiom `Box-HIR`. -/
  | box_hir (φ ψ : HDIFormula K) :
      HDIRepairedProves ((φ.imp ψ).box.imp (φ.imp (ψ.ignd.imp (φ.grasp.imp φ.ignd))))

/-- Every theorem of `HDIProves` is a theorem of `HDIRepairedProves`. -/
theorem HDIProves.toRepaired {φ : HDIFormula K} (h : HDIProves φ) : HDIRepairedProves φ := by
  induction h with
  | cpl ht => exact .cpl ht | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | k_box φ ψ => exact .k_box φ ψ | t_box φ => exact .t_box φ
  | four_box φ => exact .four_box φ | five_box φ => exact .five_box φ
  | nec_box _ ih => exact .nec_box ih | g1 φ => exact .g1 φ | g2 φ => exact .g2 φ
  | g3 φ => exact .g3 φ | g4 φ ψ => exact .g4 φ ψ | g5 φ => exact .g5 φ
  | hir _ ih => exact .hir ih | a1 φ => exact .a1 φ | a2 φ ψ => exact .a2 φ ψ
  | a3 φ => exact .a3 φ

open HDIFormula in
/-- Soundness of the repaired `HDI` calculus in any topic-sensitive model. -/
theorem HDIRepairedProves.validInModel {W : Type w} {T : Type t} [SemilatticeSup T]
    (M : TopicSensitiveModel K W T) {φ : HDIFormula K} (h : HDIRepairedProves φ) :
    φ.ValidInModel M := by
  induction h with
  | cpl ht => exact ht.validInModel M
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | k_box => intro w; simp only [satisfies_imp, satisfies_box]; exact fun h1 h2 w' ↦ h1 w' (h2 w')
  | t_box => intro w; simp only [satisfies_imp, satisfies_box]; exact fun h ↦ h w
  | nec_box _ ih => intro w; simp only [satisfies_box]; exact ih
  | four_box | g5 =>
    intro w; simp only [satisfies_imp, satisfies_box, satisfies_grasp]; exact fun h _ ↦ h
  | five_box =>
    intro w; simp only [satisfies_imp, satisfies_neg, satisfies_box]; exact fun h _ ↦ h
  | g1 | g2 | g3 | g6 => intro w; simp
  | a1 | a3 => intro w; simp; tauto
  | g4 => intro w; simp [sup_le_iff]
  | hir _ ih =>
    intro w; simp only [satisfies_imp, satisfies_ignd, satisfies_grasp]
    exact fun hφ ⟨_, _, hψ'⟩ hgφ ↦ ⟨hgφ, hφ, fun w' hne hww' hφ' ↦
      hψ' w' hne hww' (satisfies_imp.mp (ih w') hφ')⟩
  | a2 =>
    intro w; simp only [satisfies_imp, satisfies_and, satisfies_ignd, satisfies_or, topic_or]
    rintro ⟨⟨htφ, hφ, hnφ⟩, ⟨htψ, hψ, hnψ⟩⟩
    exact ⟨sup_le htφ htψ, Or.inl hφ,
      fun w' hne hww' hdisj ↦ hdisj.elim (hnφ w' hne hww') (hnψ w' hne hww')⟩
  | box_hir =>
    intro w; simp only [satisfies_imp, satisfies_box, satisfies_ignd, satisfies_grasp]
    exact fun hbox hφ ⟨_, _, hψ'⟩ hgφ ↦
      ⟨hgφ, hφ, fun w' hne hww' hφ' ↦ hψ' w' hne hww' (hbox w' hφ')⟩

/-- Soundness of system `HDI` in any topic-sensitive model. -/
theorem HDIProves.validInModel {W : Type w} {T : Type t} [SemilatticeSup T]
    (M : TopicSensitiveModel K W T) {φ : HDIFormula K} (h : HDIProves φ) :
    φ.ValidInModel M := h.toRepaired.validInModel M

/-- Soundness of system `HDI` with respect to universal validity. -/
theorem HDIProves.isValid {φ : HDIFormula K} (h : HDIProves φ) : φ.IsValid :=
  fun _ _ _ _ M ↦ h.validInModel M

/-- Soundness of the repaired `HDI` calculus with respect to universal validity. -/
theorem HDIRepairedProves.isValid {φ : HDIFormula K} (h : HDIRepairedProves φ) : φ.IsValid :=
  fun _ _ _ _ M ↦ h.validInModel M

end HDIProofSystem

end Papers.arxiv_2603_09569
