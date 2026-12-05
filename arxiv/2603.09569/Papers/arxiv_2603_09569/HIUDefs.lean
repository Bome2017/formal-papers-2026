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
# System HIU: Language, Topic-Sensitive Semantics, and Soundness

Formalizes the hyperintensional logic of *ignorance as unknown truth* (`HIU`) from Ekaterina
Kubyshkina and Mattia Petrolo, *Ignorance with(out) Grasping* (`arXiv:2603.09569v1`, Section 3.2
and Appendix B.1), together with its repaired Hilbert calculus `HIURepairedProves`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2603_09569.HIUFormula`: $\mathcal{L}_{I^u}$ syntax, variables (`varList`,
  `varSet`, `vars`), `topic`, grasping witnesses (`emVar`, `nonemptyConjMap`, `nonemptyConj`,
  `finConj`, `bar`), `evalBool`, `IsPropTautology`, `Satisfies`, `ValidInModel`, `ValidInClass`,
  `IsValid`.
- `Papers.arxiv_2603_09569.williamHIUModel`,
  `Papers.arxiv_2603_09569.exists_williamHIU_witness`
- `Papers.arxiv_2603_09569.HIUProves`, `HIUProves.validInModel`, `HIUProves.isValid`
- `Papers.arxiv_2603_09569.HIURepairedProves`, `HIUProves.toRepaired`,
  `HIURepairedProves.validInModel`, `HIURepairedProves.isValid`

## Source correspondence

- `Ignorance_without_grasping.tex` (Section 3.2, lines 422–520; Appendix B.1, lines 1090–1127).

## Formalization Notes

See `README.md#formalization-notes` for the missing `box_iu` axiom in `HIU` completeness.
-/

public section

namespace Papers.arxiv_2603_09569

universe u t w

/-- Formulas of the hyperintensional ignorance-as-unknown-truth language $\mathcal{L}_{I^u}$ over
propositional variables `K`. -/
inductive HIUFormula (K : Type u) : Type u
  | var (p : K) : HIUFormula K
  | neg (φ : HIUFormula K) : HIUFormula K
  | and (φ ψ : HIUFormula K) : HIUFormula K
  | iu (φ : HIUFormula K) : HIUFormula K
  | box (φ : HIUFormula K) : HIUFormula K

namespace HIUFormula

/-- Default formula in `HIUFormula K` when `K` is inhabited. -/
instance instInhabited {K : Type u} [Inhabited K] : Inhabited (HIUFormula K) := ⟨var default⟩

/-- `HIUFormula K` is nontrivial whenever `K` is nonempty. -/
instance instNontrivial {K : Type u} [Nonempty K] : Nontrivial (HIUFormula K) :=
  let ⟨p⟩ := ‹Nonempty K›; ⟨⟨var p, (var p).neg, by rintro ⟨⟩⟩⟩

variable {K : Type u}

/-- Derived disjunction $\varphi \lor \psi := \neg(\neg \varphi \land \neg \psi)$. -/
def or (φ ψ : HIUFormula K) : HIUFormula K := (φ.neg.and ψ.neg).neg
lemma or_def (φ ψ : HIUFormula K) : φ.or ψ = (φ.neg.and ψ.neg).neg := by rfl

/-- Derived material implication $\varphi \to \psi := \neg(\varphi \land \neg \psi)$. -/
def imp (φ ψ : HIUFormula K) : HIUFormula K := (φ.and ψ.neg).neg
lemma imp_def (φ ψ : HIUFormula K) : φ.imp ψ = (φ.and ψ.neg).neg := by rfl

/-- Derived biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land
(\psi \to \varphi)$. -/
def iff (φ ψ : HIUFormula K) : HIUFormula K := (φ.imp ψ).and (ψ.imp φ)
lemma iff_def (φ ψ : HIUFormula K) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- List of propositional variable occurrences in `φ : HIUFormula K`. -/
def varList : HIUFormula K → List K
  | .var p => [p] | .neg φ => φ.varList | .and φ ψ => φ.varList ++ ψ.varList
  | .iu φ => φ.varList | .box φ => φ.varList
lemma varList_def (φ : HIUFormula K) : φ.varList = match φ with
    | .var p => [p] | .neg ψ => ψ.varList | .and ψ χ => ψ.varList ++ χ.varList
    | .iu ψ => ψ.varList | .box ψ => ψ.varList := by cases φ <;> rfl
@[simp, grind =] theorem varList_var (p : K) : (var p).varList = [p] := by rfl
@[simp, grind =] theorem varList_neg (φ : HIUFormula K) : φ.neg.varList = φ.varList := by rfl
@[simp, grind =] theorem varList_and (φ ψ : HIUFormula K) :
    (φ.and ψ).varList = φ.varList ++ ψ.varList := by rfl
@[simp, grind =] theorem varList_iu (φ : HIUFormula K) : φ.iu.varList = φ.varList := by rfl
@[simp, grind =] theorem varList_box (φ : HIUFormula K) : φ.box.varList = φ.varList := by rfl

/-- Every formula in $\mathcal{L}_{I^u}$ contains at least one variable occurrence. -/
theorem varList_ne_nil (φ : HIUFormula K) : φ.varList ≠ [] := by
  induction φ with
  | var => simp
  | neg _ ih | iu _ ih | box _ ih => exact ih
  | and _ _ ih₁ _ => exact List.append_ne_nil_of_left_ne_nil ih₁ _

/-- Set of propositional variables occurring in `φ : HIUFormula K`. -/
def varSet (φ : HIUFormula K) : Set K := {p | p ∈ φ.varList}
lemma varSet_def (φ : HIUFormula K) : φ.varSet = {p | p ∈ φ.varList} := by rfl
theorem mem_varSet_iff {φ : HIUFormula K} {p : K} : p ∈ φ.varSet ↔ p ∈ φ.varList := by rfl

/-- Every formula in $\mathcal{L}_{I^u}$ has a nonempty variable set. -/
theorem varSet_nonempty (φ : HIUFormula K) : φ.varSet.Nonempty :=
  List.exists_mem_of_ne_nil _ φ.varList_ne_nil

@[simp, grind =] theorem varSet_var (p : K) : (var p).varSet = {p} := by ext; simp [varSet_def]
@[simp, grind =] theorem varSet_neg (φ : HIUFormula K) : φ.neg.varSet = φ.varSet := by rfl
@[simp, grind =] theorem varSet_and (φ ψ : HIUFormula K) :
    (φ.and ψ).varSet = φ.varSet ∪ ψ.varSet := by ext; simp [varSet_def]
@[simp, grind =] theorem varSet_or (φ ψ : HIUFormula K) :
    (φ.or ψ).varSet = φ.varSet ∪ ψ.varSet := by simp [or_def]
@[simp, grind =] theorem varSet_imp (φ ψ : HIUFormula K) :
    (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := by simp [imp_def]
@[simp, grind =] theorem varSet_iff (φ ψ : HIUFormula K) :
    (φ.iff ψ).varSet = φ.varSet ∪ ψ.varSet := by
  ext; simp only [iff_def, varSet_and, varSet_imp, Set.mem_union]; tauto
@[simp, grind =] theorem varSet_iu (φ : HIUFormula K) : φ.iu.varSet = φ.varSet := by rfl
@[simp, grind =] theorem varSet_box (φ : HIUFormula K) : φ.box.varSet = φ.varSet := by rfl

section Vars
variable [DecidableEq K]

/-- Finset of propositional variables occurring in `φ : HIUFormula K`. -/
def vars (φ : HIUFormula K) : Finset K := φ.varList.toFinset
lemma vars_def (φ : HIUFormula K) : φ.vars = φ.varList.toFinset := by rfl
theorem mem_vars_iff {φ : HIUFormula K} {p : K} : p ∈ φ.vars ↔ p ∈ φ.varList := by
  rw [vars_def]; exact List.mem_toFinset
theorem mem_vars_iff_mem_varSet {φ : HIUFormula K} {p : K} : p ∈ φ.vars ↔ p ∈ φ.varSet := by
  rw [vars_def, mem_varSet_iff]; exact List.mem_toFinset

/-- Every formula in $\mathcal{L}_{I^u}$ has a nonempty variable finset. -/
theorem vars_nonempty (φ : HIUFormula K) : φ.vars.Nonempty :=
  let ⟨p, hp⟩ := φ.varSet_nonempty; ⟨p, mem_vars_iff_mem_varSet.mpr hp⟩

@[simp, grind =] theorem vars_var (p : K) : (var p).vars = {p} := by simp [vars_def]
@[simp, grind =] theorem vars_neg (φ : HIUFormula K) : φ.neg.vars = φ.vars := by rfl
@[simp, grind =] theorem vars_and (φ ψ : HIUFormula K) :
    (φ.and ψ).vars = φ.vars ∪ ψ.vars := by ext; simp [vars_def]
@[simp, grind =] theorem vars_or (φ ψ : HIUFormula K) :
    (φ.or ψ).vars = φ.vars ∪ ψ.vars := by simp [or_def]
@[simp, grind =] theorem vars_imp (φ ψ : HIUFormula K) :
    (φ.imp ψ).vars = φ.vars ∪ ψ.vars := by simp [imp_def]
@[simp, grind =] theorem vars_iff (φ ψ : HIUFormula K) :
    (φ.iff ψ).vars = φ.vars ∪ ψ.vars := by
  ext; simp only [iff_def, vars_and, vars_imp, Finset.mem_union]; tauto
@[simp, grind =] theorem vars_iu (φ : HIUFormula K) : φ.iu.vars = φ.vars := by rfl
@[simp, grind =] theorem vars_box (φ : HIUFormula K) : φ.box.vars = φ.vars := by rfl
end Vars

section Topic
variable {T : Type t} [SemilatticeSup T]

/-- Topic extension $t(\varphi)$ of an atomic topic assignment `t : K → T` to `HIUFormula K`. -/
def topic (t : K → T) : HIUFormula K → T
  | .var p => t p | .neg φ => φ.topic t | .and φ ψ => φ.topic t ⊔ ψ.topic t
  | .iu φ => φ.topic t | .box φ => φ.topic t
lemma topic_def (t : K → T) (φ : HIUFormula K) :
    φ.topic t = match φ with
      | .var p => t p | .neg ψ => ψ.topic t | .and ψ χ => ψ.topic t ⊔ χ.topic t
      | .iu ψ => ψ.topic t | .box ψ => ψ.topic t := by cases φ <;> rfl
section
variable (t : K → T)
@[simp, grind =] theorem topic_var (p : K) : (var p).topic t = t p := by rfl
@[simp, grind =] theorem topic_neg (φ : HIUFormula K) : φ.neg.topic t = φ.topic t := by rfl
@[simp, grind =] theorem topic_and (φ ψ : HIUFormula K) :
    (φ.and ψ).topic t = φ.topic t ⊔ ψ.topic t := by rfl
@[simp, grind =] theorem topic_iu (φ : HIUFormula K) : φ.iu.topic t = φ.topic t := by rfl
@[simp, grind =] theorem topic_box (φ : HIUFormula K) : φ.box.topic t = φ.topic t := by rfl
@[simp, grind =] theorem topic_or (φ ψ : HIUFormula K) :
    (φ.or ψ).topic t = φ.topic t ⊔ ψ.topic t := by rfl
@[simp, grind =] theorem topic_imp (φ ψ : HIUFormula K) :
    (φ.imp ψ).topic t = φ.topic t ⊔ ψ.topic t := by rfl
@[simp, grind =] theorem topic_iff (φ ψ : HIUFormula K) :
    (φ.iff ψ).topic t = φ.topic t ⊔ ψ.topic t := by simp [iff_def, sup_comm]
end

/-- A formula topic lies below `x` iff every variable topic in `φ.varSet` lies below `x`. -/
theorem topic_le_iff_forall_varSet {t : K → T} {φ : HIUFormula K} {x : T} :
    φ.topic t ≤ x ↔ ∀ p ∈ φ.varSet, t p ≤ x := by
  induction φ with
  | var p => simp
  | neg _ ih | iu _ ih | box _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, or_imp, forall_and]

/-- Topic monotonicity in variable occurrences: `ψ.varSet ⊆ φ.varSet` implies
`ψ.topic t ≤ φ.topic t`. -/
theorem topic_le_of_varSet_subset {t : K → T} {φ ψ : HIUFormula K} (h : ψ.varSet ⊆ φ.varSet) :
    ψ.topic t ≤ φ.topic t :=
  topic_le_iff_forall_varSet.mpr fun p hp ↦ topic_le_iff_forall_varSet.mp le_rfl p (h hp)

/-- Agreement of `HIUFormula.topic` with the nonempty finset supremum over `φ.vars`. -/
theorem topic_eq_finset_sup' [DecidableEq K] (t : K → T) (φ : HIUFormula K) :
    φ.topic t = φ.vars.sup' φ.vars_nonempty t :=
  le_antisymm
    (topic_le_iff_forall_varSet.mpr fun _ hp ↦ Finset.le_sup' t (mem_vars_iff_mem_varSet.mpr hp))
    (Finset.sup'_le _ _ fun _ hp ↦ topic_le_iff_forall_varSet.mp le_rfl _
      (mem_vars_iff_mem_varSet.mp hp))
end Topic

/-- Atomic excluded middle tautology $p \lor \neg p$. -/
def emVar (p : K) : HIUFormula K := (var p).or (var p).neg
lemma emVar_def (p : K) : emVar p = (var p).or (var p).neg := by rfl

/-- Right-associated conjunction of mapped formulas over a nonempty list. -/
def nonemptyConjMap {α : Type*} (f : α → HIUFormula K) : (l : List α) → l ≠ [] → HIUFormula K
  | [a], _ => f a
  | a :: b :: tl, _ => (f a).and (nonemptyConjMap f (b :: tl) (List.cons_ne_nil _ _))
lemma nonemptyConjMap_def {α : Type*} (f : α → HIUFormula K) (l : List α) (hl : l ≠ []) :
    nonemptyConjMap f l hl = match l, hl with
      | [a], _ => f a
      | a :: b :: tl, _ => (f a).and (nonemptyConjMap f (b :: tl) (List.cons_ne_nil _ _)) := by
  cases l with | nil => exact absurd rfl hl | cons _ tl => cases tl <;> rfl
@[simp, grind =] theorem nonemptyConjMap_singleton {α : Type*} (f : α → HIUFormula K)
    (a : α) (hl : [a] ≠ []) : nonemptyConjMap f [a] hl = f a := by rfl
@[simp, grind =] theorem nonemptyConjMap_cons_cons {α : Type*} (f : α → HIUFormula K)
    (a b : α) (tl : List α) (hl : a :: b :: tl ≠ []) : nonemptyConjMap f (a :: b :: tl) hl =
      (f a).and (nonemptyConjMap f (b :: tl) (List.cons_ne_nil _ _)) := by rfl

/-- Conjunction of a nonempty list of `HIUFormula` formulas. -/
def nonemptyConj (l : List (HIUFormula K)) (hl : l ≠ []) : HIUFormula K := nonemptyConjMap id l hl
lemma nonemptyConj_def (l : List (HIUFormula K)) (hl : l ≠ []) :
    nonemptyConj l hl = nonemptyConjMap id l hl := by rfl
@[simp, grind =] theorem nonemptyConj_singleton (φ : HIUFormula K) (hl : [φ] ≠ []) :
    nonemptyConj [φ] hl = φ := by rfl
@[simp, grind =] theorem nonemptyConj_cons_cons (φ ψ : HIUFormula K) (tl : List (HIUFormula K))
    (hl : φ :: ψ :: tl ≠ []) : nonemptyConj (φ :: ψ :: tl) hl =
      φ.and (nonemptyConj (ψ :: tl) (List.cons_ne_nil _ _)) := by rfl

/-- Indexed finite conjunction $\bigwedge_{j=1}^k \varphi_j$ for `k ≥ 1` (`Fin (k + 1)`). -/
def finConj : {k : ℕ} → (Fin (k + 1) → HIUFormula K) → HIUFormula K
  | 0, φ => φ 0 | _ + 1, φ => (φ 0).and (finConj fun i ↦ φ i.succ)
lemma finConj_def {k : ℕ} (φ : Fin (k + 1) → HIUFormula K) : finConj φ = match k with
    | 0 => φ 0 | _ + 1 => (φ 0).and (finConj fun i ↦ φ i.succ) := by cases k <;> rfl
@[simp, grind =] theorem finConj_zero (φ : Fin 1 → HIUFormula K) : finConj φ = φ 0 := by rfl
@[simp, grind =] theorem finConj_succ {k : ℕ} (φ : Fin (k + 2) → HIUFormula K) :
    finConj φ = (φ 0).and (finConj fun i ↦ φ i.succ) := by rfl

/-- Syntactic grasping witness $\bar{\varphi} := \bigwedge_{x \in \mathrm{Var}(\varphi)}
(x \lor \neg x)$. -/
def bar (φ : HIUFormula K) : HIUFormula K := nonemptyConjMap emVar φ.varList φ.varList_ne_nil
lemma bar_def (φ : HIUFormula K) :
    φ.bar = nonemptyConjMap emVar φ.varList φ.varList_ne_nil := by rfl
@[simp, grind =] theorem bar_var (p : K) : (var p).bar = (var p).or (var p).neg := by rfl

/-- Atomic excluded middle `emVar p` equals `(var p).bar`. -/
theorem emVar_eq_bar_var (p : K) : emVar p = (var p).bar := by rfl

private lemma mem_varList_nonemptyConjMap_emVar (l : List K) (hl : l ≠ []) (p : K) :
    p ∈ (nonemptyConjMap emVar l hl).varList ↔ p ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a tl ih => cases tl with
    | nil => simp [emVar_def, or_def]
    | cons b tl' => simp [ih (List.cons_ne_nil b tl'), emVar_def, or_def]

/-- Variable set preservation of `φ.bar`. -/
@[simp, grind =] theorem varSet_bar (φ : HIUFormula K) : φ.bar.varSet = φ.varSet := by
  rw [bar_def]; ext p; exact mem_varList_nonemptyConjMap_emVar φ.varList φ.varList_ne_nil p

/-- Topic preservation of `φ.bar`. -/
@[simp, grind =] theorem topic_bar {T : Type t} [SemilatticeSup T] (t : K → T)
    (φ : HIUFormula K) : φ.bar.topic t = φ.topic t :=
  le_antisymm (topic_le_of_varSet_subset φ.varSet_bar.subset)
    (topic_le_of_varSet_subset φ.varSet_bar.superset)

/-- Classical Boolean evaluation of an `HIUFormula K` relative to `ν` on atomic, $I^u$, and
$\Box$-subformulas. -/
def evalBool (ν : HIUFormula K → Bool) : HIUFormula K → Bool
  | .var p => ν (.var p) | .neg φ => !(φ.evalBool ν)
  | .and φ ψ => (φ.evalBool ν) && (ψ.evalBool ν)
  | .iu φ => ν (.iu φ) | .box φ => ν (.box φ)
lemma evalBool_def (ν : HIUFormula K → Bool) (φ : HIUFormula K) :
    φ.evalBool ν = match φ with
      | .var p => ν (.var p) | .neg ψ => !(ψ.evalBool ν)
      | .and ψ χ => (ψ.evalBool ν) && (χ.evalBool ν)
      | .iu ψ => ν (.iu ψ) | .box ψ => ν (.box ψ) := by cases φ <;> rfl
section
variable (ν : HIUFormula K → Bool)
@[simp, grind =] theorem evalBool_var (p : K) : (var p).evalBool ν = ν (.var p) := by rfl
@[simp, grind =] theorem evalBool_neg (φ : HIUFormula K) :
    φ.neg.evalBool ν = !(φ.evalBool ν) := by rfl
@[simp, grind =] theorem evalBool_and (φ ψ : HIUFormula K) :
    (φ.and ψ).evalBool ν = (φ.evalBool ν && ψ.evalBool ν) := by rfl
@[simp, grind =] theorem evalBool_or (φ ψ : HIUFormula K) :
    (φ.or ψ).evalBool ν = (φ.evalBool ν || ψ.evalBool ν) := by
  cases h₁ : φ.evalBool ν <;> cases h₂ : ψ.evalBool ν <;> simp [or_def, h₁, h₂]
@[simp, grind =] theorem evalBool_imp (φ ψ : HIUFormula K) :
    (φ.imp ψ).evalBool ν = (!(φ.evalBool ν) || ψ.evalBool ν) := by
  cases h₁ : φ.evalBool ν <;> cases h₂ : ψ.evalBool ν <;> simp [imp_def, h₁, h₂]
@[simp, grind =] theorem evalBool_iff (φ ψ : HIUFormula K) :
    (φ.iff ψ).evalBool ν = (φ.evalBool ν == ψ.evalBool ν) := by
  cases h₁ : φ.evalBool ν <;> cases h₂ : ψ.evalBool ν <;> simp [iff_def, h₁, h₂]
@[simp, grind =] theorem evalBool_iu (φ : HIUFormula K) : φ.iu.evalBool ν = ν (.iu φ) := by rfl
@[simp, grind =] theorem evalBool_box (φ : HIUFormula K) : φ.box.evalBool ν = ν (.box φ) := by rfl
end

/-- Classical propositional tautology predicate for `HIUFormula K`. -/
def IsPropTautology (φ : HIUFormula K) : Prop :=
  ∀ ν : HIUFormula K → Bool, φ.evalBool ν = true
lemma isPropTautology_def (φ : HIUFormula K) :
    φ.IsPropTautology = (∀ ν : HIUFormula K → Bool, φ.evalBool ν = true) := by rfl
@[simp, grind =] theorem isPropTautology_iff {φ : HIUFormula K} :
    φ.IsPropTautology ↔ ∀ ν : HIUFormula K → Bool, φ.evalBool ν = true := by rfl

section Semantics
variable {W : Type w} {T : Type t} [SemilatticeSup T]

/-- Tarskian satisfaction $(M, w) \models \varphi$ for `HIUFormula` on a topic-sensitive model. -/
def Satisfies (M : TopicSensitiveModel K W T) (w : W) : HIUFormula K → Prop
  | .var p => w ∈ M.val p | .neg φ => ¬ φ.Satisfies M w
  | .and φ ψ => φ.Satisfies M w ∧ ψ.Satisfies M w | .box φ => ∀ w' : W, φ.Satisfies M w'
  | .iu φ => ¬ (φ.topic M.topic.topicAssign ≤ M.topic.grasped) ∨
      (φ.Satisfies M w ∧ ∃ w' : W, (w, w') ∈ M.rel ∧ ¬ φ.Satisfies M w')
lemma satisfies_def (M : TopicSensitiveModel K W T) (w : W) (φ : HIUFormula K) :
    φ.Satisfies M w = match φ with
      | .var p => w ∈ M.val p | .neg ψ => ¬ ψ.Satisfies M w
      | .and ψ χ => ψ.Satisfies M w ∧ χ.Satisfies M w | .box ψ => ∀ w' : W, ψ.Satisfies M w'
      | .iu ψ => ¬ (ψ.topic M.topic.topicAssign ≤ M.topic.grasped) ∨
          (ψ.Satisfies M w ∧ ∃ w' : W, (w, w') ∈ M.rel ∧ ¬ ψ.Satisfies M w') := by cases φ <;> rfl

section
variable {M : TopicSensitiveModel K W T} {w : W}
@[simp, grind =] theorem satisfies_var {p : K} : (var p).Satisfies M w ↔ w ∈ M.val p := by rfl
@[simp, grind =] theorem satisfies_neg {φ : HIUFormula K} :
    φ.neg.Satisfies M w ↔ ¬ φ.Satisfies M w := by rfl
@[simp, grind =] theorem satisfies_and {φ ψ : HIUFormula K} :
    (φ.and ψ).Satisfies M w ↔ φ.Satisfies M w ∧ ψ.Satisfies M w := by rfl
@[simp, grind =] theorem satisfies_or {φ ψ : HIUFormula K} :
    (φ.or ψ).Satisfies M w ↔ φ.Satisfies M w ∨ ψ.Satisfies M w := by simp [or_def]; tauto
@[simp, grind =] theorem satisfies_imp {φ ψ : HIUFormula K} :
    (φ.imp ψ).Satisfies M w ↔ (φ.Satisfies M w → ψ.Satisfies M w) := by simp [imp_def]
@[simp, grind =] theorem satisfies_iff {φ ψ : HIUFormula K} :
    (φ.iff ψ).Satisfies M w ↔ (φ.Satisfies M w ↔ ψ.Satisfies M w) := by simp [iff_def]; tauto
@[simp, grind =] theorem satisfies_box {φ : HIUFormula K} :
    φ.box.Satisfies M w ↔ ∀ w' : W, φ.Satisfies M w' := by rfl
@[simp, grind =] theorem satisfies_iu {φ : HIUFormula K} :
    φ.iu.Satisfies M w ↔ ¬ (φ.topic M.topic.topicAssign ≤ M.topic.grasped) ∨
      (φ.Satisfies M w ∧ ∃ w' : W, (w, w') ∈ M.rel ∧ ¬ φ.Satisfies M w') := by rfl

/-- Negated $I^u$ satisfaction characterization: topic grasped and either $\varphi$ fails at $w$
or holds at every $R$-successor of $w$. -/
theorem satisfies_neg_iu_iff {φ : HIUFormula K} :
    φ.iu.neg.Satisfies M w ↔ φ.topic M.topic.topicAssign ≤ M.topic.grasped ∧
      (¬ φ.Satisfies M w ∨ ∀ w' : W, (w, w') ∈ M.rel → φ.Satisfies M w') := by
  simp only [satisfies_neg, satisfies_iu, not_or, not_not, not_and_or]; push Not; rfl

/-- Satisfaction of an indexed finite conjunction `finConj`. -/
@[simp, grind =] theorem satisfies_finConj {k : ℕ} {φ : Fin (k + 1) → HIUFormula K} :
    (finConj φ).Satisfies M w ↔ ∀ i : Fin (k + 1), (φ i).Satisfies M w := by
  induction k with | zero => simp | succ k ih => simp [Fin.forall_fin_succ, ih]
end

/-- Every world of every topic-sensitive model satisfies the grasping tautology `φ.bar`. -/
theorem satisfies_bar (M : TopicSensitiveModel K W T) (w : W) (φ : HIUFormula K) :
    φ.bar.Satisfies M w := by
  rw [bar_def]
  suffices ∀ (l : List K) (hl : l ≠ []), (nonemptyConjMap emVar l hl).Satisfies M w from
    this φ.varList φ.varList_ne_nil
  intro l hl; induction l with
  | nil => exact absurd rfl hl
  | cons a tl ih => cases tl with
    | nil => simp [emVar_def, Classical.em]
    | cons b tl' => exact ⟨by simp [emVar_def, Classical.em], ih (List.cons_ne_nil b tl')⟩

/-- Centered grasping equivalence: `M, w ⊨ ¬ I^u \bar{φ}` iff `t(φ) ≤ \mathfrak{K}`. -/
theorem satisfies_neg_iu_bar_iff (M : TopicSensitiveModel K W T) (w : W) (φ : HIUFormula K) :
    φ.bar.iu.neg.Satisfies M w ↔ φ.topic M.topic.topicAssign ≤ M.topic.grasped := by
  simp [satisfies_bar]

/-- Un-grasping equivalence: `M, w ⊨ I^u \bar{φ}` iff `¬ (t(φ) ≤ \mathfrak{K})`. -/
theorem satisfies_iu_bar_iff (M : TopicSensitiveModel K W T) (w : W) (φ : HIUFormula K) :
    φ.bar.iu.Satisfies M w ↔ ¬ (φ.topic M.topic.topicAssign ≤ M.topic.grasped) :=
  not_not.symm.trans (satisfies_neg_iu_bar_iff M w φ).not

/-- Agreement between Boolean evaluation at the characteristic valuation of `(M, w)` and
Tarskian satisfaction `φ.Satisfies M w`. -/
theorem evalBool_decide_iff_satisfies (M : TopicSensitiveModel K W T) (w : W)
    (φ : HIUFormula K) :
    φ.evalBool (fun ψ ↦ by classical exact decide (ψ.Satisfies M w)) = true ↔
      φ.Satisfies M w := by
  classical
  induction φ with
  | var _ | iu _ | box _ => simp
  | neg _ ih => simp [Bool.eq_false_iff, ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Validity of `φ : HIUFormula K` in a topic-sensitive model `M`: `∀ w, φ.Satisfies M w`. -/
def ValidInModel (M : TopicSensitiveModel K W T) (φ : HIUFormula K) : Prop :=
  ∀ w : W, φ.Satisfies M w
lemma validInModel_def (M : TopicSensitiveModel K W T) (φ : HIUFormula K) :
    φ.ValidInModel M = ∀ w : W, φ.Satisfies M w := by rfl
@[simp, grind =] theorem validInModel_iff {M : TopicSensitiveModel K W T} {φ : HIUFormula K} :
    φ.ValidInModel M ↔ ∀ w : W, φ.Satisfies M w := by rfl

/-- Modus ponens for `HIUFormula.ValidInModel`. -/
theorem ValidInModel.mp {M : TopicSensitiveModel K W T} {φ ψ : HIUFormula K}
    (himp : (φ.imp ψ).ValidInModel M) (hφ : φ.ValidInModel M) : ψ.ValidInModel M :=
  fun w ↦ satisfies_imp.mp (himp w) (hφ w)

/-- Every classical propositional tautology is valid in every topic-sensitive model. -/
theorem IsPropTautology.validInModel {φ : HIUFormula K} (h : φ.IsPropTautology)
    (M : TopicSensitiveModel K W T) : φ.ValidInModel M := by
  intro w; rw [← evalBool_decide_iff_satisfies M w φ]; exact isPropTautology_iff.mp h _
end Semantics

/-- Validity of `φ : HIUFormula K` in a class `C` of topic-sensitive models with nonempty
world carriers. -/
def ValidInClass
    (C : ∀ ⦃W : Type w⦄ ⦃T : Type t⦄ [SemilatticeSup T], TopicSensitiveModel K W T → Prop)
    (φ : HIUFormula K) : Prop :=
  ∀ ⦃W : Type w⦄ [Nonempty W] ⦃T : Type t⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
    C M → φ.ValidInModel M
lemma validInClass_def
    (C : ∀ ⦃W : Type w⦄ ⦃T : Type t⦄ [SemilatticeSup T], TopicSensitiveModel K W T → Prop)
    (φ : HIUFormula K) : φ.ValidInClass C = ∀ ⦃W : Type w⦄ [Nonempty W] ⦃T : Type t⦄
      [SemilatticeSup T] (M : TopicSensitiveModel K W T), C M → φ.ValidInModel M := by rfl
@[simp, grind =] theorem validInClass_iff
    {C : ∀ ⦃W : Type w⦄ ⦃T : Type t⦄ [SemilatticeSup T], TopicSensitiveModel K W T → Prop}
    {φ : HIUFormula K} : φ.ValidInClass C ↔ ∀ ⦃W : Type w⦄ [Nonempty W] ⦃T : Type t⦄
      [SemilatticeSup T] (M : TopicSensitiveModel K W T), C M → φ.ValidInModel M := by rfl

/-- Universal validity of `φ : HIUFormula K` across all topic-sensitive models in universe `u`
with nonempty worlds. -/
def IsValid (φ : HIUFormula K) : Prop :=
  ∀ ⦃W : Type u⦄ [Nonempty W] ⦃T : Type u⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
    φ.ValidInModel M
lemma isValid_def (φ : HIUFormula K) : φ.IsValid =
    ∀ ⦃W : Type u⦄ [Nonempty W] ⦃T : Type u⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
      φ.ValidInModel M := by rfl
@[simp, grind =] theorem isValid_iff {φ : HIUFormula K} : φ.IsValid ↔
    ∀ ⦃W : Type u⦄ [Nonempty W] ⦃T : Type u⦄ [SemilatticeSup T] (M : TopicSensitiveModel K W T),
      φ.ValidInModel M := by rfl
end HIUFormula

section WilliamModel

/-- William III two-world, two-topic benchmark model for $\mathtt{HIU}$ where `p` is grasped,
both `p` and `q` hold everywhere, and any `q ≠ p` has an ungrasped topic. -/
noncomputable def williamHIUModel {K : Type u} (p : K) : TopicSensitiveModel K Bool Bool where
  rel := {pair | pair.1 = false}
  val _ := Set.univ
  topic := TopicModel.ofGraspedSet {p}
lemma williamHIUModel_def {K : Type u} (p : K) : williamHIUModel p =
    ⟨{pair | pair.1 = false}, fun _ ↦ Set.univ, TopicModel.ofGraspedSet {p}⟩ := by rfl
@[simp, grind =] theorem williamHIUModel_rel {K : Type u} (p : K) :
    (williamHIUModel p).rel = {pair | pair.1 = false} := by rfl
@[simp, grind =] theorem williamHIUModel_val {K : Type u} (p : K) :
    (williamHIUModel p).val = fun _ ↦ Set.univ := by rfl
@[simp, grind =] theorem williamHIUModel_topic {K : Type u} (p : K) :
    (williamHIUModel p).topic = TopicModel.ofGraspedSet {p} := by rfl

/-- In `williamHIUModel p`, $p \leftrightarrow (p \land (q \lor \neg q))$ is valid. -/
theorem williamHIUModel_validInModel_equiv {K : Type u} (p q : K) :
    ((HIUFormula.var p).iff
      ((HIUFormula.var p).and ((HIUFormula.var q).or (HIUFormula.var q).neg))).ValidInModel
        (williamHIUModel p) := by intro w; simp

/-- In `williamHIUModel p` at `w = false`, the agent is not ignorant that `p`. -/
theorem williamHIUModel_satisfies_neg_iu_var {K : Type u} (p : K) :
    (HIUFormula.var p).iu.neg.Satisfies (williamHIUModel p) false := by simp

/-- In `williamHIUModel p` at `w = false`, for any `q ≠ p`, the agent is ignorant that
$p \land (q \lor \neg q)$. -/
theorem williamHIUModel_satisfies_iu_conj {K : Type u} {p q : K} (hpq : p ≠ q) :
    ((HIUFormula.var p).and ((HIUFormula.var q).or (HIUFormula.var q).neg)).iu.Satisfies
      (williamHIUModel p) false := by
  rw [HIUFormula.satisfies_iu, HIUFormula.topic_and, HIUFormula.topic_or, HIUFormula.topic_neg,
    HIUFormula.topic_var, HIUFormula.topic_var, sup_idem, williamHIUModel_topic]
  exact Or.inl fun h ↦ hpq.symm ((TopicModel.ofGraspedSet_topicAssign_le_grasped_iff _ _).mp
    (sup_le_iff.mp h).2)

/-- Over any nontrivial variable type `K`, there exist distinct atoms `p ≠ q` and a
topic-sensitive model separating $I^u p$ from $I^u (p \land (q \lor \neg q))$ despite the
validity of $p \leftrightarrow (p \land (q \lor \neg q))$. -/
theorem exists_williamHIU_witness {K : Type u} [Nontrivial K] :
    ∃ (p q : K) (_ : p ≠ q) (M : TopicSensitiveModel K Bool Bool) (w : Bool),
      ((HIUFormula.var p).iff
        ((HIUFormula.var p).and ((HIUFormula.var q).or (HIUFormula.var q).neg))).ValidInModel M ∧
      (HIUFormula.var p).iu.neg.Satisfies M w ∧
      ((HIUFormula.var p).and ((HIUFormula.var q).or (HIUFormula.var q).neg)).iu.Satisfies M w :=
  let ⟨p, q, hpq⟩ := exists_pair_ne K
  ⟨p, q, hpq, williamHIUModel p, false, williamHIUModel_validInModel_equiv p q,
    williamHIUModel_satisfies_neg_iu_var p, williamHIUModel_satisfies_iu_conj hpq⟩
end WilliamModel

section HIUProofSystem
variable {K : Type u}

/-- Hilbert-style proof system $\mathtt{HIU}$ for hyperintensional ignorance as unknown truth. -/
inductive HIUProves {K : Type u} : HIUFormula K → Prop
  | cpl {φ : HIUFormula K} : φ.IsPropTautology → HIUProves φ
  | mp {φ ψ : HIUFormula K} : HIUProves (φ.imp ψ) → HIUProves φ → HIUProves ψ
  | k_box (φ ψ : HIUFormula K) : HIUProves ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  | t_box (φ : HIUFormula K) : HIUProves (φ.box.imp φ)
  | four_box (φ : HIUFormula K) : HIUProves (φ.box.imp φ.box.box)
  | five_box (φ : HIUFormula K) : HIUProves (φ.box.neg.imp φ.box.neg.box)
  | nec_box {φ : HIUFormula K} : HIUProves φ → HIUProves φ.box
  | a1 (φ : HIUFormula K) : HIUProves ((φ.iu.and φ.bar.iu.neg).imp φ)
  | a2 (φ : HIUFormula K) : HIUProves (φ.bar.iu.neg.imp (φ.or φ.neg).iu.neg)
  | a3 (φ ψ : HIUFormula K) : HIUProves ((φ.iu.neg.and ψ.iu.neg).imp (φ.and ψ).iu.neg)
  | a4 (φ : HIUFormula K) : HIUProves (φ.bar.iu.neg.imp φ.bar.iu.neg.box)
  | a5 (φ : HIUFormula K) : HIUProves (φ.bar.iu.imp φ.iu)
  | a6 (φ ψ : HIUFormula K) :
      HIUProves ((φ.and (φ.bar.iu.neg.and (ψ.bar.iu.neg.and (φ.or ψ).iu))).imp φ.iu)
  | a7 (φ ψ : HIUFormula K) :
      HIUProves (((φ.or ψ).iu.neg.and (φ.imp ψ).iu.neg).imp ψ.iu.neg)
  | a8 {φ ψ : HIUFormula K} : ψ.varSet ⊆ φ.varSet → HIUProves (φ.bar.iu.neg.imp ψ.bar.iu.neg)
  | nec_iu {φ : HIUFormula K} : HIUProves φ → HIUProves (φ.bar.iu.neg.imp φ.iu.neg)
  | re_iu {φ ψ : HIUFormula K} : HIUProves (φ.iff ψ) →
      HIUProves ((φ.bar.iu.neg.and ψ.bar.iu.neg).imp (φ.iu.neg.iff ψ.iu.neg))

/-- Repaired Hilbert calculus for $\mathtt{HIU}$ extending `HIUProves` with the sound bridge axiom
`box_iu`: $(\Box\varphi \land \neg I^u\bar{\varphi}) \to \neg I^u\varphi$. -/
inductive HIURepairedProves {K : Type u} : HIUFormula K → Prop
  | cpl {φ : HIUFormula K} : φ.IsPropTautology → HIURepairedProves φ
  | mp {φ ψ : HIUFormula K} :
      HIURepairedProves (φ.imp ψ) → HIURepairedProves φ → HIURepairedProves ψ
  | k_box (φ ψ : HIUFormula K) : HIURepairedProves ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  | t_box (φ : HIUFormula K) : HIURepairedProves (φ.box.imp φ)
  | four_box (φ : HIUFormula K) : HIURepairedProves (φ.box.imp φ.box.box)
  | five_box (φ : HIUFormula K) : HIURepairedProves (φ.box.neg.imp φ.box.neg.box)
  | nec_box {φ : HIUFormula K} : HIURepairedProves φ → HIURepairedProves φ.box
  | a1 (φ : HIUFormula K) : HIURepairedProves ((φ.iu.and φ.bar.iu.neg).imp φ)
  | a2 (φ : HIUFormula K) : HIURepairedProves (φ.bar.iu.neg.imp (φ.or φ.neg).iu.neg)
  | a3 (φ ψ : HIUFormula K) :
      HIURepairedProves ((φ.iu.neg.and ψ.iu.neg).imp (φ.and ψ).iu.neg)
  | a4 (φ : HIUFormula K) : HIURepairedProves (φ.bar.iu.neg.imp φ.bar.iu.neg.box)
  | a5 (φ : HIUFormula K) : HIURepairedProves (φ.bar.iu.imp φ.iu)
  | a6 (φ ψ : HIUFormula K) :
      HIURepairedProves ((φ.and (φ.bar.iu.neg.and (ψ.bar.iu.neg.and (φ.or ψ).iu))).imp φ.iu)
  | a7 (φ ψ : HIUFormula K) :
      HIURepairedProves (((φ.or ψ).iu.neg.and (φ.imp ψ).iu.neg).imp ψ.iu.neg)
  | a8 {φ ψ : HIUFormula K} :
      ψ.varSet ⊆ φ.varSet → HIURepairedProves (φ.bar.iu.neg.imp ψ.bar.iu.neg)
  | nec_iu {φ : HIUFormula K} :
      HIURepairedProves φ → HIURepairedProves (φ.bar.iu.neg.imp φ.iu.neg)
  | re_iu {φ ψ : HIUFormula K} : HIURepairedProves (φ.iff ψ) →
      HIURepairedProves ((φ.bar.iu.neg.and ψ.bar.iu.neg).imp (φ.iu.neg.iff ψ.iu.neg))
  | box_iu (φ : HIUFormula K) : HIURepairedProves ((φ.box.and φ.bar.iu.neg).imp φ.iu.neg)

/-- Every theorem of `HIUProves` is a theorem of `HIURepairedProves`. -/
theorem HIUProves.toRepaired {φ : HIUFormula K} (h : HIUProves φ) : HIURepairedProves φ := by
  induction h with
  | cpl ht => exact .cpl ht | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | k_box φ ψ => exact .k_box φ ψ | t_box φ => exact .t_box φ
  | four_box φ => exact .four_box φ | five_box φ => exact .five_box φ
  | nec_box _ ih => exact .nec_box ih | a1 φ => exact .a1 φ | a2 φ => exact .a2 φ
  | a3 φ ψ => exact .a3 φ ψ | a4 φ => exact .a4 φ | a5 φ => exact .a5 φ
  | a6 φ ψ => exact .a6 φ ψ | a7 φ ψ => exact .a7 φ ψ | a8 hsub => exact .a8 hsub
  | nec_iu _ ih => exact .nec_iu ih | re_iu _ ih => exact .re_iu ih

section Soundness
open HIUFormula

/-- Soundness of `HIURepairedProves` in every topic-sensitive model across arbitrary universes. -/
theorem HIURepairedProves.validInModel {W : Type w} {T : Type t} [SemilatticeSup T]
    (M : TopicSensitiveModel K W T) {φ : HIUFormula K} (h : HIURepairedProves φ) :
    φ.ValidInModel M := by
  induction h with
  | cpl ht => exact ht.validInModel M
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | k_box φ ψ =>
    intro w; simp only [satisfies_imp, satisfies_box]; exact fun h1 h2 w' ↦ h1 w' (h2 w')
  | t_box φ => intro w; simp only [satisfies_imp, satisfies_box]; exact fun hw ↦ hw w
  | four_box φ => intro w; simp only [satisfies_imp, satisfies_box]; exact fun hw _ w' ↦ hw w'
  | five_box φ =>
    intro w; simp only [satisfies_imp, satisfies_neg, satisfies_box]; exact fun hn _ ↦ hn
  | nec_box _ ih => intro w; simp only [satisfies_box]; exact ih
  | a1 φ =>
    intro w; simp only [satisfies_imp, satisfies_and, satisfies_iu]; rw [satisfies_neg_iu_bar_iff]
    exact fun ⟨h, htop⟩ ↦ h.elim (absurd htop) And.left
  | a2 φ =>
    intro w; rw [satisfies_imp, satisfies_neg_iu_bar_iff, satisfies_neg_iu_iff]
    exact fun htop ↦ ⟨by simpa, Or.inr fun w' _ ↦ by simp [Classical.em]⟩
  | a3 φ ψ =>
    intro w; rw [satisfies_imp, satisfies_and, satisfies_neg_iu_iff, satisfies_neg_iu_iff,
      satisfies_neg_iu_iff]; rintro ⟨⟨htφ, hφ⟩, ⟨htψ, hψ⟩⟩
    refine ⟨by simpa [sup_le_iff] using ⟨htφ, htψ⟩, ?_⟩
    rcases hφ with hnφ | haφ
    · exact Or.inl fun h ↦ hnφ h.1
    · exact hψ.elim (fun hnψ ↦ Or.inl fun h ↦ hnψ h.2)
        (fun haψ ↦ Or.inr fun w' hw ↦ ⟨haφ w' hw, haψ w' hw⟩)
  | a4 φ =>
    intro w; rw [satisfies_imp, satisfies_box]
    exact fun hbar w' ↦ (satisfies_neg_iu_bar_iff M w' φ).mpr
      ((satisfies_neg_iu_bar_iff M w φ).mp hbar)
  | a5 φ => intro w; rw [satisfies_imp, satisfies_iu_bar_iff, satisfies_iu]; exact Or.inl
  | a6 φ ψ =>
    intro w; simp only [satisfies_imp, satisfies_and]; rw [satisfies_neg_iu_bar_iff,
      satisfies_neg_iu_bar_iff, satisfies_iu, satisfies_iu]
    rintro ⟨hφ, htopφ, htopψ, hnot | ⟨_, ⟨w', hww', hn⟩⟩⟩
    · exact absurd (by simpa [sup_le_iff] using ⟨htopφ, htopψ⟩) hnot
    · simp only [satisfies_or, not_or] at hn; exact Or.inr ⟨hφ, ⟨w', hww', hn.1⟩⟩
  | a7 φ ψ =>
    intro w; rw [satisfies_imp, satisfies_and, satisfies_neg_iu_iff, satisfies_neg_iu_iff,
      satisfies_neg_iu_iff]; rintro ⟨⟨htor, hor⟩, ⟨_, himp⟩⟩
    refine ⟨(sup_le_iff.mp (by simpa using htor)).2, ?_⟩
    by_cases hψ : ψ.Satisfies M w
    · refine Or.inr fun w' hww' ↦ (satisfies_or.mp ((hor.resolve_left fun hn ↦
        hn (satisfies_or.mpr (Or.inr hψ))) w' hww')).elim (satisfies_imp.mp
          ((himp.resolve_left fun hn ↦ hn (satisfies_imp.mpr fun _ ↦ hψ)) w' hww')) id
    · exact Or.inl hψ
  | a8 hsub =>
    intro w; rw [satisfies_imp, satisfies_neg_iu_bar_iff, satisfies_neg_iu_bar_iff]
    exact fun htop ↦ le_trans (topic_le_of_varSet_subset hsub) htop
  | nec_iu _ ih =>
    intro w; rw [satisfies_imp, satisfies_neg_iu_bar_iff, satisfies_neg_iu_iff]
    exact fun htop ↦ ⟨htop, Or.inr fun w' _ ↦ ih w'⟩
  | @re_iu φ ψ _ ih =>
    intro w; rw [satisfies_imp, satisfies_and, satisfies_neg_iu_bar_iff,
      satisfies_neg_iu_bar_iff, satisfies_iff, satisfies_neg_iu_iff, satisfies_neg_iu_iff]
    rintro ⟨htφ, htψ⟩
    have he : ∀ u, φ.Satisfies M u ↔ ψ.Satisfies M u := fun u ↦ satisfies_iff.mp (ih u)
    refine ⟨fun ⟨_, h⟩ ↦ ⟨htψ, h.elim (fun n ↦ Or.inl (n ∘ (he w).mpr))
        (fun a ↦ Or.inr fun u hu ↦ (he u).mp (a u hu))⟩,
      fun ⟨_, h⟩ ↦ ⟨htφ, h.elim (fun n ↦ Or.inl (n ∘ (he w).mp))
        (fun a ↦ Or.inr fun u hu ↦ (he u).mpr (a u hu))⟩⟩
  | box_iu φ =>
    intro w; rw [satisfies_imp, satisfies_and, satisfies_box, satisfies_neg_iu_bar_iff,
      satisfies_neg_iu_iff]
    rintro ⟨hbox, htop⟩; exact ⟨htop, Or.inr fun w' _ ↦ hbox w'⟩

/-- Soundness of `HIURepairedProves` across all nonempty topic-sensitive models. -/
theorem HIURepairedProves.isValid {φ : HIUFormula K} (h : HIURepairedProves φ) : φ.IsValid :=
  fun _ _ _ _ M ↦ h.validInModel M

/-- Soundness of `HIUProves` in every topic-sensitive model across arbitrary universes. -/
theorem HIUProves.validInModel {W : Type w} {T : Type t} [SemilatticeSup T]
    (M : TopicSensitiveModel K W T) {φ : HIUFormula K} (h : HIUProves φ) : φ.ValidInModel M :=
  h.toRepaired.validInModel M

/-- Soundness of `HIUProves` across all nonempty topic-sensitive models. -/
theorem HIUProves.isValid {φ : HIUFormula K} (h : HIUProves φ) : φ.IsValid :=
  fun _ _ _ _ M ↦ h.validInModel M

end Soundness
end HIUProofSystem

end Papers.arxiv_2603_09569
