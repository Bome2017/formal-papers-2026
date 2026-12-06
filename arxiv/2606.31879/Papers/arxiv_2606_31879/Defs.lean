module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim de Groot, João Marcos, Rodrigo
   Stefanes, "Intuitionistic K is a Bisimulation-Invariant Fragment of Intuitionistic
   First-Order Logic", arXiv:2606.31879 (arXiv:2606.31879v1),
   https://arxiv.org/abs/2606.31879v1, DOI: https://doi.org/10.4204/EPTCS.447.26. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Countable.Defs
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Intuitionistic First-Order Syntax, Kripke Structures, Consecutions, and Consequence

This module formalizes Section 2 together with the consequence definitions of
Section 5 (`AiML.tex:909-917`) and constant expansions of Section 6 (`AiML.tex:1011-1017`) of
Jim de Groot, João Marcos, and Rodrigo Stefanes, *"Intuitionistic K is a Bisimulation-Invariant
Fragment of Intuitionistic First-Order Logic"* (`arXiv:2606.31879v1`, EPTCS 447, 2026,
pp. 464–483), under standard Lean axioms:

- Equality-free intuitionistic first-order terms (`IFOLTerm`) and formulas (`IFOLFormula`) over an
  arbitrary `FirstOrder.Language` signature `L` (using `L.Constants` and `L.Relations`) and
  variable type `Var`, derived connectives (`top`, `neg`, `iff`, `conjList`, `disjList`), free
  variables (`freeVars`), parameter lifting and variable-to-constant substitution along `L[[P]]`,
  and countability over countable signatures (`IFOLFormula.instCountable`).
- Classical world-fiber structures (`CLStructure`), intuitionistic first-order Kripke structures
  (`ILStructure`), recursive Kripke forcing (`ILStructure.Forces`),
  failure of atomic formulas outside the local world domain (`not_forces_atom_of_notMem_dom`),
  persistence along world order (`ILStructure.Forces.mono`), free-variable
  locality (`forces_congr_freeVars`), and single-variable evaluation (`ForcesAt1`).
- Consecutions (`Consecution`), finite subconsecutions, consecution separation and finite
  separability (`Separates`, `SeparableIn`, `FinitelySeparableIn`, `SatisfiesSet`, `RefutesSet`,
  `SatisfiableIn`, `FinitelySatisfiableIn`), global semantic
  consequence and logical equivalence (`Entails`, `LogicallyEquivalent`), world-local one-variable
  consequence and equivalence (`LocEntails1`, `LocEquivalent1`), and constant expansions
  (`ILStructure.withParams`, `ILStructure.withConstants`).

## Main declarations

- `Papers.arxiv_2606_31879.IFOLTerm`, `Papers.arxiv_2606_31879.IFOLFormula`
- `Papers.arxiv_2606_31879.CLStructure`, `Papers.arxiv_2606_31879.ILStructure`
- `Papers.arxiv_2606_31879.ILStructure.Forces`,
  `Papers.arxiv_2606_31879.ILStructure.Forces.mono`
- `Papers.arxiv_2606_31879.Consecution`, `Papers.arxiv_2606_31879.ILStructure.Separates`
- `Papers.arxiv_2606_31879.Entails`, `Papers.arxiv_2606_31879.LogicallyEquivalent`
- `Papers.arxiv_2606_31879.LocEntails1`, `Papers.arxiv_2606_31879.LocEquivalent1`
- `Papers.arxiv_2606_31879.ILStructure.withParams`,
  `Papers.arxiv_2606_31879.ILStructure.withConstants`

## Source correspondence

- `AiML.tex` (`arXiv:2606.31879v1`):
  - Definition at `AiML.tex:202-215`: `IFOLTerm`, `IFOLFormula`.
  - Definition at `AiML.tex:217-222`: `CLStructure`.
  - Definition 2.3 (`AiML.tex:224-279`): `ILStructure`, `ILStructure.definedConsts`,
    `ILStructure.worldCLStructure`, `ILStructure.evalTerm`, `ILStructure.Forces`,
    `ILStructure.ForcesAt1`.
  - Lemma 2.4 (`AiML.tex:287-289`): `ILStructure.Forces.mono`.
  - Definition 2.5 (`AiML.tex:291-296`): `Consecution`, `Consecution.IsSubconsecution`,
    `Consecution.IsFiniteSubconsecution`, `Consecution.HasFreeVarsIn`.
  - Definition 2.6 (`AiML.tex:298-315`): `ILStructure.Separates`,
    `ILStructure.SeparableIn`, `ILStructure.FinitelySeparableIn`, `ILStructure.SatisfiesSet`,
    `ILStructure.RefutesSet`, `ILStructure.SatisfiableIn`, `ILStructure.FinitelySatisfiableIn`.
  - Definition at `AiML.tex:909-917`: `Entails`, `LogicallyEquivalent` (together with world-local
    one-variable counterparts `LocEntails1`, `LocEquivalent1`).
  - Definition at `AiML.tex:1011-1017`: `ILStructure.withParams`, `ILStructure.withConstants`.

## Formalization Notes

None in Section 2; world-local one-variable consequence (`LocEntails1`, `LocEquivalent1`) is
defined alongside global consequence (`Entails`, `LogicallyEquivalent`) for the repaired Section 7
characterization theorem (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2606_31879

open FirstOrder FirstOrder.Language

universe u v z z₁ z₂ w d p

/-! ### Equality-Free Intuitionistic First-Order Syntax -/

/-- Terms of the function-free signature `L` over variable type `Var`, consisting of variables
`Sum.inl x` (`x : Var`) and constant symbols `Sum.inr c` (`c : L.Constants`). -/
abbrev IFOLTerm (L : Language.{u, v}) (Var : Type z) : Type (max u z) :=
  Var ⊕ L.Constants

/-- Equality-free intuitionistic first-order formulas over signature `L` and variable type `Var`
with primitive connectives `⊥`, `∧`, `∨`, `→` and quantifiers `∀`, `∃`. -/
inductive IFOLFormula (L : Language.{u, v}) (Var : Type z) : Type (max u v z) where
  /-- Atomic relational formula $P(t_1, \ldots, t_n)$ for an $n$-ary relation symbol $P$. -/
  | atom {n : ℕ} (P : L.Relations n) (ts : Fin n → IFOLTerm L Var) : IFOLFormula L Var
  /-- Syntactic falsum $\bot$. -/
  | bot : IFOLFormula L Var
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : IFOLFormula L Var) : IFOLFormula L Var
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : IFOLFormula L Var) : IFOLFormula L Var
  /-- Intuitionistic implication $\varphi \to \psi$. -/
  | imp (φ ψ : IFOLFormula L Var) : IFOLFormula L Var
  /-- Universal quantification $\forall x\, \varphi$. -/
  | all (x : Var) (φ : IFOLFormula L Var) : IFOLFormula L Var
  /-- Existential quantification $\exists x\, \varphi$. -/
  | ex (x : Var) (φ : IFOLFormula L Var) : IFOLFormula L Var

namespace IFOLFormula

variable {L : Language.{u, v}} {Var : Type z}

/-- Derived verum $\top := \bot \to \bot$. -/
def top : IFOLFormula L Var := .imp .bot .bot

lemma top_def : (top : IFOLFormula L Var) = .imp .bot .bot := by rfl

/-- Derived intuitionistic negation $\neg \varphi := \varphi \to \bot$. -/
def neg (φ : IFOLFormula L Var) : IFOLFormula L Var := .imp φ .bot

lemma neg_def (φ : IFOLFormula L Var) : φ.neg = .imp φ .bot := by rfl

/-- Derived bi-implication
$\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : IFOLFormula L Var) : IFOLFormula L Var := .and (.imp φ ψ) (.imp ψ φ)

lemma iff_def (φ ψ : IFOLFormula L Var) : φ.iff ψ = .and (.imp φ ψ) (.imp ψ φ) := by rfl

/-- Default formula $\bot$. -/
instance instInhabited : Inhabited (IFOLFormula L Var) := ⟨.bot⟩

/-- Finite list conjunction $\bigwedge l$ with empty conjunction $\top$. -/
def conjList : List (IFOLFormula L Var) → IFOLFormula L Var
  | [] => .top
  | φ :: l => .and φ (conjList l)

lemma conjList_def (l : List (IFOLFormula L Var)) :
    conjList l = match l with | [] => .top | φ :: l' => .and φ (conjList l') := by
  cases l <;> rfl

@[simp, grind =]
theorem conjList_nil : conjList ([] : List (IFOLFormula L Var)) = .top := by rfl

@[simp, grind =]
theorem conjList_cons (φ : IFOLFormula L Var) (l : List (IFOLFormula L Var)) :
    conjList (φ :: l) = .and φ (conjList l) := by rfl

/-- Finite list disjunction $\bigvee l$ with empty disjunction $\bot$. -/
def disjList : List (IFOLFormula L Var) → IFOLFormula L Var
  | [] => .bot
  | φ :: l => .or φ (disjList l)

lemma disjList_def (l : List (IFOLFormula L Var)) :
    disjList l = match l with | [] => .bot | φ :: l' => .or φ (disjList l') := by
  cases l <;> rfl

@[simp, grind =]
theorem disjList_nil : disjList ([] : List (IFOLFormula L Var)) = .bot := by rfl

@[simp, grind =]
theorem disjList_cons (φ : IFOLFormula L Var) (l : List (IFOLFormula L Var)) :
    disjList (φ :: l) = .or φ (disjList l) := by rfl

/-- Set of variables occurring in a term `t : IFOLTerm L Var`. -/
def termVars : IFOLTerm L Var → Set Var
  | .inl x => {x}
  | .inr _ => ∅

lemma termVars_def (t : IFOLTerm L Var) :
    termVars t = match t with | .inl x => {x} | .inr _ => ∅ := by
  cases t <;> rfl

@[simp, grind =]
theorem termVars_inl (x : Var) : termVars (.inl x : IFOLTerm L Var) = {x} := by rfl

@[simp, grind =]
theorem termVars_inr (c : L.Constants) : termVars (.inr c : IFOLTerm L Var) = ∅ := by rfl

theorem finite_termVars (t : IFOLTerm L Var) : (termVars t).Finite := by
  cases t <;> simp

/-- Set of free variables occurring in an intuitionistic first-order formula. -/
def freeVars : IFOLFormula L Var → Set Var
  | .atom _ ts => ⋃ j, termVars (ts j)
  | .bot => ∅
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .all x φ => φ.freeVars \ {x}
  | .ex x φ => φ.freeVars \ {x}

lemma freeVars_def (φ : IFOLFormula L Var) :
    φ.freeVars = match φ with
      | .atom _ ts => ⋃ j, termVars (ts j)
      | .bot => ∅
      | .and ψ χ => ψ.freeVars ∪ χ.freeVars
      | .or ψ χ => ψ.freeVars ∪ χ.freeVars
      | .imp ψ χ => ψ.freeVars ∪ χ.freeVars
      | .all x ψ => ψ.freeVars \ {x}
      | .ex x ψ => ψ.freeVars \ {x} := by
  cases φ <;> rfl

@[simp, grind =]
theorem freeVars_atom {n : ℕ} (P : L.Relations n) (ts : Fin n → IFOLTerm L Var) :
    (atom P ts).freeVars = ⋃ j, termVars (ts j) := by rfl

@[simp, grind =]
theorem freeVars_bot : (bot : IFOLFormula L Var).freeVars = ∅ := by rfl

@[simp, grind =]
theorem freeVars_and (φ ψ : IFOLFormula L Var) :
    (φ.and ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp, grind =]
theorem freeVars_or (φ ψ : IFOLFormula L Var) :
    (φ.or ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp, grind =]
theorem freeVars_imp (φ ψ : IFOLFormula L Var) :
    (φ.imp ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp, grind =]
theorem freeVars_all (x : Var) (φ : IFOLFormula L Var) :
    (all x φ).freeVars = φ.freeVars \ {x} := by rfl

@[simp, grind =]
theorem freeVars_ex (x : Var) (φ : IFOLFormula L Var) :
    (ex x φ).freeVars = φ.freeVars \ {x} := by rfl

@[simp, grind =]
theorem freeVars_top : (top : IFOLFormula L Var).freeVars = ∅ := by
  simp [top_def]

@[simp, grind =]
theorem freeVars_neg (φ : IFOLFormula L Var) : φ.neg.freeVars = φ.freeVars := by
  simp [neg_def]

/-- Every formula `φ : IFOLFormula L Var` has only finitely many free variables. -/
theorem finite_freeVars (φ : IFOLFormula L Var) : φ.freeVars.Finite := by
  induction φ with
  | atom _ ts => exact Set.finite_iUnion fun j ↦ finite_termVars (ts j)
  | bot => exact Set.finite_empty
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | all _ _ ih | ex _ _ ih => exact ih.sdiff

/-- Lift a term from `L` to the constant expansion `L[[P]]`. -/
def liftTermWithParams (P : Type p) : IFOLTerm L Var → IFOLTerm (L[[P]]) Var
  | .inl x => .inl x
  | .inr c => .inr ((L.lhomWithConstants P).onFunction c)

@[simp, grind =]
theorem liftTermWithParams_inl (P : Type p) (x : Var) :
    liftTermWithParams P (.inl x : IFOLTerm L Var) = .inl x := by rfl

theorem liftTermWithParams_inr (P : Type p) (c : L.Constants) :
    liftTermWithParams P (.inr c : IFOLTerm L Var) =
      .inr ((L.lhomWithConstants P).onFunction c) := by rfl

@[simp, grind =]
theorem termVars_liftTermWithParams (P : Type p) (t : IFOLTerm L Var) :
    termVars (liftTermWithParams P t) = termVars t := by
  cases t <;> rfl

/-- Canonical syntactic inclusion of `IFOLFormula L Var` into `IFOLFormula (L[[P]]) Var`. -/
def liftWithParams (P : Type p) : IFOLFormula L Var → IFOLFormula (L[[P]]) Var
  | .atom R ts =>
      .atom ((L.lhomWithConstants P).onRelation R) (fun j ↦ liftTermWithParams P (ts j))
  | .bot => .bot
  | .and φ ψ => .and (φ.liftWithParams P) (ψ.liftWithParams P)
  | .or φ ψ => .or (φ.liftWithParams P) (ψ.liftWithParams P)
  | .imp φ ψ => .imp (φ.liftWithParams P) (ψ.liftWithParams P)
  | .all x φ => .all x (φ.liftWithParams P)
  | .ex x φ => .ex x (φ.liftWithParams P)

theorem liftWithParams_atom (P : Type p) {n : ℕ} (R : L.Relations n)
    (ts : Fin n → IFOLTerm L Var) :
    (atom R ts).liftWithParams P =
      .atom ((L.lhomWithConstants P).onRelation R) (fun j ↦ liftTermWithParams P (ts j)) := by rfl

@[simp, grind =]
theorem liftWithParams_bot (P : Type p) :
    (bot : IFOLFormula L Var).liftWithParams P = .bot := by rfl

@[simp, grind =]
theorem liftWithParams_and (P : Type p) (φ ψ : IFOLFormula L Var) :
    (φ.and ψ).liftWithParams P = .and (φ.liftWithParams P) (ψ.liftWithParams P) := by rfl

@[simp, grind =]
theorem liftWithParams_or (P : Type p) (φ ψ : IFOLFormula L Var) :
    (φ.or ψ).liftWithParams P = .or (φ.liftWithParams P) (ψ.liftWithParams P) := by rfl

@[simp, grind =]
theorem liftWithParams_imp (P : Type p) (φ ψ : IFOLFormula L Var) :
    (φ.imp ψ).liftWithParams P = .imp (φ.liftWithParams P) (ψ.liftWithParams P) := by rfl

@[simp, grind =]
theorem liftWithParams_all (P : Type p) (x : Var) (φ : IFOLFormula L Var) :
    (all x φ).liftWithParams P = .all x (φ.liftWithParams P) := by rfl

@[simp, grind =]
theorem liftWithParams_ex (P : Type p) (x : Var) (φ : IFOLFormula L Var) :
    (ex x φ).liftWithParams P = .ex x (φ.liftWithParams P) := by rfl

@[simp, grind =]
theorem freeVars_liftWithParams (P : Type p) (φ : IFOLFormula L Var) :
    (φ.liftWithParams P).freeVars = φ.freeVars := by
  induction φ with
  | atom _ ts =>
    rw [liftWithParams_atom, freeVars_atom, freeVars_atom]
    simp only [termVars_liftTermWithParams]
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih | ex _ _ ih => simp [ih]

/-- Replace variable `x` in an `L[[P]]`-term by the added parameter constant `L.con a`. -/
noncomputable def substTermVarToParam {P : Type p} (x : Var) (a : P) :
    IFOLTerm (L[[P]]) Var → IFOLTerm (L[[P]]) Var
  | .inl y => by classical exact if y = x then .inr (L.con a) else .inl y
  | .inr c => .inr c

/-- Replace all free occurrences of variable `x` in an `L[[P]]`-formula by `L.con a`. -/
noncomputable def substVarToParam {P : Type p} (x : Var) (a : P) :
    IFOLFormula (L[[P]]) Var → IFOLFormula (L[[P]]) Var
  | .atom R ts => .atom R (fun j ↦ substTermVarToParam x a (ts j))
  | .bot => .bot
  | .and φ ψ => .and (φ.substVarToParam x a) (ψ.substVarToParam x a)
  | .or φ ψ => .or (φ.substVarToParam x a) (ψ.substVarToParam x a)
  | .imp φ ψ => .imp (φ.substVarToParam x a) (ψ.substVarToParam x a)
  | .all y φ => by classical exact if y = x then .all y φ else .all y (φ.substVarToParam x a)
  | .ex y φ => by classical exact if y = x then .ex y φ else .ex y (φ.substVarToParam x a)

theorem freeVars_substVarToParam_subset {P : Type p} (x : Var) (a : P)
    (φ : IFOLFormula (L[[P]]) Var) :
    (φ.substVarToParam x a).freeVars ⊆ φ.freeVars \ {x} := by
  classical
  induction φ with
  | atom R ts =>
    intro z hz
    simp only [substVarToParam, freeVars_atom, Set.mem_iUnion] at hz
    rcases hz with ⟨j, hj⟩
    cases htj : ts j with
    | inl y =>
      rw [htj, substTermVarToParam] at hj
      by_cases hyx : y = x
      · simp [hyx] at hj
      · rw [ite_eq_right_iff.mpr fun h ↦ (hyx h).elim, termVars_inl, Set.mem_singleton_iff] at hj
        subst hj
        exact ⟨Set.mem_iUnion.mpr ⟨j, by simp [htj]⟩, hyx⟩
    | inr c =>
      simp [htj, substTermVarToParam] at hj
  | bot => simp [substVarToParam]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    intro z hz
    simp only [substVarToParam, freeVars_and, freeVars_or, freeVars_imp, Set.mem_union] at hz
    rcases hz with hz | hz
    · exact ⟨Or.inl (ih₁ hz).1, (ih₁ hz).2⟩
    · exact ⟨Or.inr (ih₂ hz).1, (ih₂ hz).2⟩
  | all y ψ ih | ex y ψ ih =>
    intro z hz
    by_cases hyx : y = x
    · subst hyx
      simpa [substVarToParam] using hz
    · simp only [substVarToParam, ite_eq_right_iff.mpr fun h ↦ (hyx h).elim, freeVars_all,
        freeVars_ex, Set.mem_sdiff, Set.mem_singleton_iff] at hz
      exact ⟨⟨(ih hz.1).1, hz.2⟩, (ih hz.1).2⟩

private abbrev FormulaToken (L : Language.{u, v}) (Var : Type z) : Type (max u v z) :=
  Fin 6 ⊕ Var ⊕ (Σ n : ℕ, L.Relations n × (Fin n → IFOLTerm L Var))

private def encodeList : IFOLFormula L Var → List (FormulaToken L Var)
  | .atom P ts => [.inr (.inr ⟨_, P, ts⟩)]
  | .bot => [.inl 0]
  | .and φ ψ => .inl 1 :: (encodeList φ ++ encodeList ψ)
  | .or φ ψ => .inl 2 :: (encodeList φ ++ encodeList ψ)
  | .imp φ ψ => .inl 3 :: (encodeList φ ++ encodeList ψ)
  | .all x φ => .inl 4 :: .inr (.inl x) :: encodeList φ
  | .ex x φ => .inl 5 :: .inr (.inl x) :: encodeList φ

private theorem encodeList_append_inj (φ ψ : IFOLFormula L Var)
    (l₁ l₂ : List (FormulaToken L Var))
    (h : encodeList φ ++ l₁ = encodeList ψ ++ l₂) : φ = ψ ∧ l₁ = l₂ := by
  induction φ generalizing ψ l₁ l₂ with
  | atom P ts =>
    cases ψ with
    | atom P' ts' =>
      simp only [encodeList, List.singleton_append, List.cons.injEq, Sum.inr.injEq] at h
      rcases h with ⟨hsigma, rfl⟩
      have hn : _ = _ := congrArg Sigma.fst hsigma
      cases hn
      have hp := eq_of_heq (Sigma.mk.inj hsigma).2
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | _ => simp [encodeList] at h
  | bot =>
    cases ψ with
    | bot =>
      simp only [encodeList, List.singleton_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | _ => simp [encodeList] at h
  | and _ _ ih₁ ih₂ =>
    cases ψ with
    | and _ _ =>
      simp only [encodeList, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hrest⟩ := ih₁ _ _ _ h
      obtain ⟨rfl, rfl⟩ := ih₂ _ _ _ hrest
      exact ⟨rfl, rfl⟩
    | _ => simp [encodeList] at h
  | or _ _ ih₁ ih₂ =>
    cases ψ with
    | or _ _ =>
      simp only [encodeList, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hrest⟩ := ih₁ _ _ _ h
      obtain ⟨rfl, rfl⟩ := ih₂ _ _ _ hrest
      exact ⟨rfl, rfl⟩
    | _ => simp [encodeList] at h
  | imp _ _ ih₁ ih₂ =>
    cases ψ with
    | imp _ _ =>
      simp only [encodeList, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hrest⟩ := ih₁ _ _ _ h
      obtain ⟨rfl, rfl⟩ := ih₂ _ _ _ hrest
      exact ⟨rfl, rfl⟩
    | _ => simp [encodeList] at h
  | all x _ ih =>
    cases ψ with
    | all _ _ =>
      simp only [encodeList, List.cons_append, List.cons.injEq, Sum.inr.injEq, Sum.inl.injEq,
        true_and] at h
      rcases h with ⟨rfl, hrest⟩
      obtain ⟨rfl, rfl⟩ := ih _ _ _ hrest
      exact ⟨rfl, rfl⟩
    | _ => simp [encodeList] at h
  | ex x _ ih =>
    cases ψ with
    | ex _ _ =>
      simp only [encodeList, List.cons_append, List.cons.injEq, Sum.inr.injEq, Sum.inl.injEq,
        true_and] at h
      rcases h with ⟨rfl, hrest⟩
      obtain ⟨rfl, rfl⟩ := ih _ _ _ hrest
      exact ⟨rfl, rfl⟩
    | _ => simp [encodeList] at h

/-- Over a countable signature `L` and countable variable type `Var`, the formula type
`IFOLFormula L Var` is countable. -/
instance instCountable [Countable L.Symbols] [Countable Var] :
    Countable (IFOLFormula L Var) := by
  have hconst : Countable L.Constants := by
    have hf : Function.Injective (fun c : L.Constants ↦ (⟨0, c⟩ : Σ l, L.Functions l)) :=
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    exact hf.countable
  have hrel : Countable (Σ n : ℕ, L.Relations n) :=
    Function.Injective.countable (f := fun x : Σ n, L.Relations n ↦ (Sum.inr x : L.Symbols))
      Sum.inr_injective
  have hreln : ∀ n : ℕ, Countable (L.Relations n) := fun n ↦
    Function.Injective.countable (f := fun r : L.Relations n ↦ (⟨n, r⟩ : Σ l, L.Relations l))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  have _htok : Countable (FormulaToken L Var) := inferInstance
  refine Function.Injective.countable (f := encodeList) fun φ ψ h ↦ ?_
  exact (encodeList_append_inj φ ψ [] [] (by simpa using h)).1

end IFOLFormula

/-! ### Classical World Fibers and Intuitionistic First-Order Kripke Structures -/

/-- A classical structure (`\CL`-structure, `AiML.tex:217-222`) over a subset of defined constants
`CnstW : Set L.Constants` and carrier `D`, consisting of a nonempty domain, interpretations for
each `c ∈ CnstW`, and $n$-ary relations on `D` for each predicate symbol. -/
structure CLStructure (L : Language.{u, v}) (CnstW : Set L.Constants) (D : Type d) :
    Type (max u v d) where
  /-- Nonemptiness of the classical domain $D$. -/
  nonempty_dom : Nonempty D
  /-- Interpretation $\mathscr{I}(c) \in D$ of each defined constant $c \in \mathrm{Cnst}_w$. -/
  constInterp : CnstW → D
  /-- Interpretation $\mathscr{I}(P) \subseteq D^n$ of each $n$-ary predicate symbol $P$. -/
  relInterp : ∀ {n : ℕ}, L.Relations n → Set (Fin n → D)

/-- An intuitionistic first-order Kripke structure (`\IL`-structure,
`AiML.tex:224-239`) over a signature `L`, world poset `(W, ≤)`, and union domain carrier
$D = D_{\mathfrak{M}} = \bigcup_{w \in W} D_w$. -/
@[ext]
structure ILStructure (L : Language.{u, v}) (W : Type w) [PartialOrder W] (D : Type d) :
    Type (max u v w d) where
  /-- Nonemptiness of the world poset $W$. -/
  nonempty_worlds : Nonempty W
  /-- Local world domain $D_w \subseteq D$ at each world $w \in W$. -/
  dom : W → Set D
  /-- Every local world domain $D_w$ is nonempty. -/
  dom_nonempty : ∀ w : W, (dom w).Nonempty
  /-- Monotonicity of domains: $w \le w' \implies D_w \subseteq D_{w'}$. -/
  dom_mono : ∀ ⦃w w' : W⦄, w ≤ w' → dom w ⊆ dom w'
  /-- The ambient carrier $D$ equals $\bigcup_{w \in W} D_w$. -/
  exists_mem_dom : ∀ d : D, ∃ w : W, d ∈ dom w
  /-- Global constant interpretation $c^{\mathfrak{M}} \in \bigcup_{w \in W} D_w$. -/
  constMap : L.Constants → D
  /-- Local predicate interpretation $\mathscr{I}_w(P) \subseteq D_w^n$ at world $w$. -/
  relMap : ∀ (_ : W) {n : ℕ}, L.Relations n → Set (Fin n → D)
  /-- Every tuple in $\mathscr{I}_w(P)$ has all coordinates inside $D_w$. -/
  relMap_subset_dom :
    ∀ (w : W) {n : ℕ} (P : L.Relations n) ⦃xs : Fin n → D⦄,
      xs ∈ relMap w P → ∀ j : Fin n, xs j ∈ dom w
  /-- Monotonicity of predicate interpretations: $w \le w' \implies \mathscr{I}_w(P) \subseteq
  \mathscr{I}_{w'}(P)$. -/
  relMap_mono :
    ∀ ⦃w w' : W⦄, w ≤ w' → ∀ {n : ℕ} (P : L.Relations n), relMap w P ⊆ relMap w' P

namespace ILStructure

section Semantics

variable {L : Language.{u, v}} {Var : Type z} {W : Type w} [PartialOrder W] {D : Type d}

/-- The union domain $D = D_{\mathfrak{M}}$ of any `\IL`-structure is nonempty. -/
theorem nonempty_domain (M : ILStructure L W D) : Nonempty D := by
  obtain ⟨w⟩ := M.nonempty_worlds
  obtain ⟨d, _⟩ := M.dom_nonempty w
  exact ⟨d⟩

/-- Subset $\mathrm{Cnst}_w = \{c \in \mathrm{Cnst} \mid c^{\mathfrak{M}} \in D_w\}$ of constants
defined at world `w`. -/
def definedConsts (M : ILStructure L W D) (w : W) : Set L.Constants :=
  {c : L.Constants | M.constMap c ∈ M.dom w}

lemma definedConsts_def (M : ILStructure L W D) (w : W) :
    M.definedConsts w = {c : L.Constants | M.constMap c ∈ M.dom w} := by rfl

@[simp, grind =]
theorem mem_definedConsts_iff {M : ILStructure L W D} {w : W} {c : L.Constants} :
    c ∈ M.definedConsts w ↔ M.constMap c ∈ M.dom w := by rfl

/-- Classical `\CL`-structure $\mathfrak{C}_w = (D_w, \mathscr{I}_w)$ at world `w`. -/
def worldCLStructure (M : ILStructure L W D) (w : W) :
    CLStructure L (M.definedConsts w) (M.dom w) where
  nonempty_dom := (M.dom_nonempty w).to_subtype
  constInterp c := ⟨M.constMap c.1, c.2⟩
  relInterp P := {xs | (fun j ↦ (xs j).1) ∈ M.relMap w P}

/-- Update an assignment `ρ : Var → D` at variable `x` with value `d` (`ρ[x := d]`). -/
noncomputable def updateAssign (ρ : Var → D) (x : Var) (d : D) : Var → D :=
  fun y ↦ by classical exact if y = x then d else ρ y

lemma updateAssign_def (ρ : Var → D) (x : Var) (d : D) :
    updateAssign ρ x d = fun y ↦ by classical exact if y = x then d else ρ y := by rfl

@[simp, grind =]
theorem updateAssign_self (ρ : Var → D) (x : Var) (d : D) :
    updateAssign ρ x d x = d := by
  simp [updateAssign]

@[simp, grind =]
theorem updateAssign_of_ne (ρ : Var → D) {x y : Var} (d : D) (h : y ≠ x) :
    updateAssign ρ x d y = ρ y := by
  classical
  simp [updateAssign, h]

theorem updateAssign_comm (ρ : Var → D) {x y : Var} (hxy : x ≠ y) (d e : D) :
    updateAssign (updateAssign ρ x d) y e = updateAssign (updateAssign ρ y e) x d := by
  classical
  ext z
  by_cases hzy : z = y
  · subst hzy
    simp [updateAssign, hxy.symm]
  · by_cases hzx : z = x
    · subst hzx
      simp [updateAssign, hxy]
    · simp [updateAssign, hzy, hzx]

@[simp, grind =]
theorem updateAssign_idem (ρ : Var → D) (x : Var) (d e : D) :
    updateAssign (updateAssign ρ x d) x e = updateAssign ρ x e := by
  classical
  ext z
  by_cases hzx : z = x <;> simp [updateAssign, hzx]

/-- Extension $\rho^{\mathfrak{M}} : \mathrm{Var} \oplus \mathrm{Cnst} \to D_{\mathfrak{M}}$ of an
assignment `ρ` by `M.constMap`. -/
def evalTerm (M : ILStructure L W D) (ρ : Var → D) : IFOLTerm L Var → D :=
  Sum.elim ρ M.constMap

lemma evalTerm_def (M : ILStructure L W D) (ρ : Var → D) :
    M.evalTerm ρ = Sum.elim ρ M.constMap := by rfl

@[simp, grind =]
theorem evalTerm_inl (M : ILStructure L W D) (ρ : Var → D) (x : Var) :
    M.evalTerm ρ (.inl x) = ρ x := by rfl

@[simp, grind =]
theorem evalTerm_inr (M : ILStructure L W D) (ρ : Var → D) (c : L.Constants) :
    M.evalTerm ρ (.inr c) = M.constMap c := by rfl

/-- Intuitionistic Kripke forcing $\mathfrak{M}, w \Vdash^\rho \varphi$ (`AiML.tex:246-271`). -/
def Forces (M : ILStructure L W D) : W → (Var → D) → IFOLFormula L Var → Prop
  | w, ρ, .atom P ts => (fun j ↦ M.evalTerm ρ (ts j)) ∈ M.relMap w P
  | _, _, .bot => False
  | w, ρ, .and φ ψ => M.Forces w ρ φ ∧ M.Forces w ρ ψ
  | w, ρ, .or φ ψ => M.Forces w ρ φ ∨ M.Forces w ρ ψ
  | w, ρ, .imp φ ψ => ∀ ⦃w' : W⦄, w ≤ w' → M.Forces w' ρ φ → M.Forces w' ρ ψ
  | w, ρ, .all x φ =>
      ∀ ⦃w' : W⦄, w ≤ w' → ∀ d ∈ M.dom w', M.Forces w' (updateAssign ρ x d) φ
  | w, ρ, .ex x φ => ∃ d ∈ M.dom w, M.Forces w (updateAssign ρ x d) φ

@[simp, grind =]
theorem forces_atom (M : ILStructure L W D) (w : W) (ρ : Var → D) {n : ℕ}
    (P : L.Relations n) (ts : Fin n → IFOLTerm L Var) :
    M.Forces w ρ (.atom P ts) ↔ (fun j ↦ M.evalTerm ρ (ts j)) ∈ M.relMap w P := by rfl

@[simp]
theorem forces_bot (M : ILStructure L W D) (w : W) (ρ : Var → D) :
    ¬ M.Forces w ρ .bot :=
  fun (h : M.Forces w ρ .bot) ↦ h

@[simp, grind =]
theorem forces_and (M : ILStructure L W D) (w : W) (ρ : Var → D) (φ ψ : IFOLFormula L Var) :
    M.Forces w ρ (.and φ ψ) ↔ M.Forces w ρ φ ∧ M.Forces w ρ ψ := by rfl

@[simp, grind =]
theorem forces_or (M : ILStructure L W D) (w : W) (ρ : Var → D) (φ ψ : IFOLFormula L Var) :
    M.Forces w ρ (.or φ ψ) ↔ M.Forces w ρ φ ∨ M.Forces w ρ ψ := by rfl

@[simp, grind =]
theorem forces_imp (M : ILStructure L W D) (w : W) (ρ : Var → D) (φ ψ : IFOLFormula L Var) :
    M.Forces w ρ (.imp φ ψ) ↔
      ∀ ⦃w' : W⦄, w ≤ w' → M.Forces w' ρ φ → M.Forces w' ρ ψ := by rfl

@[simp, grind =]
theorem forces_all (M : ILStructure L W D) (w : W) (ρ : Var → D) (x : Var)
    (φ : IFOLFormula L Var) :
    M.Forces w ρ (.all x φ) ↔
      ∀ ⦃w' : W⦄, w ≤ w' → ∀ d ∈ M.dom w', M.Forces w' (updateAssign ρ x d) φ := by rfl

@[simp, grind =]
theorem forces_ex (M : ILStructure L W D) (w : W) (ρ : Var → D) (x : Var)
    (φ : IFOLFormula L Var) :
    M.Forces w ρ (.ex x φ) ↔ ∃ d ∈ M.dom w, M.Forces w (updateAssign ρ x d) φ := by rfl

@[simp]
theorem forces_top (M : ILStructure L W D) (w : W) (ρ : Var → D) :
    M.Forces w ρ .top :=
  fun _ _ (h : M.Forces _ ρ .bot) ↦ False.elim h

@[simp, grind =]
theorem forces_neg (M : ILStructure L W D) (w : W) (ρ : Var → D) (φ : IFOLFormula L Var) :
    M.Forces w ρ φ.neg ↔ ∀ ⦃w' : W⦄, w ≤ w' → ¬ M.Forces w' ρ φ := by rfl

theorem forces_iff (M : ILStructure L W D) (w : W) (ρ : Var → D) (φ ψ : IFOLFormula L Var) :
    M.Forces w ρ (φ.iff ψ) ↔
      (∀ ⦃w' : W⦄, w ≤ w' → M.Forces w' ρ φ → M.Forces w' ρ ψ) ∧
        (∀ ⦃w' : W⦄, w ≤ w' → M.Forces w' ρ ψ → M.Forces w' ρ φ) := by rfl

@[simp, grind =]
theorem forces_conjList (M : ILStructure L W D) (w : W) (ρ : Var → D)
    (l : List (IFOLFormula L Var)) :
    M.Forces w ρ (IFOLFormula.conjList l) ↔ ∀ φ ∈ l, M.Forces w ρ φ := by
  induction l with
  | nil => exact iff_of_true (M.forces_top w ρ) (by simp)
  | cons _ _ ih => simp [M.forces_and, ih]

@[simp, grind =]
theorem forces_disjList (M : ILStructure L W D) (w : W) (ρ : Var → D)
    (l : List (IFOLFormula L Var)) :
    M.Forces w ρ (IFOLFormula.disjList l) ↔ ∃ φ ∈ l, M.Forces w ρ φ := by
  induction l with
  | nil => exact iff_of_false (M.forces_bot w ρ) (by simp)
  | cons _ _ ih => simp [M.forces_or, ih]

/-- If any term `ts j` evaluates outside `M.dom w`, the atomic formula `P(t₁, …, tₙ)` is refuted
at `w` (`AiML.tex:281`). -/
theorem not_forces_atom_of_notMem_dom (M : ILStructure L W D) (w : W) (ρ : Var → D) {n : ℕ}
    (P : L.Relations n) (ts : Fin n → IFOLTerm L Var) (j : Fin n)
    (hj : M.evalTerm ρ (ts j) ∉ M.dom w) :
    ¬ M.Forces w ρ (.atom P ts) :=
  fun h ↦ hj (M.relMap_subset_dom w P h j)

/-- **Persistence** (Lemma 2.4, `AiML.tex:287-289`): if `w ≤ w'` and
$\mathfrak{M}, w \Vdash^\rho \varphi$, then $\mathfrak{M}, w' \Vdash^\rho \varphi$. -/
theorem Forces.mono {M : ILStructure L W D} {w w' : W} (hww' : w ≤ w') {ρ : Var → D}
    {φ : IFOLFormula L Var} (h : M.Forces w ρ φ) : M.Forces w' ρ φ := by
  induction φ generalizing w w' ρ with
  | atom P _ => exact M.relMap_mono hww' P h
  | bot => exact False.elim h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hww' h.1, ih₂ hww' h.2⟩
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ hww' h₁)) (fun h₂ ↦ Or.inr (ih₂ hww' h₂))
  | imp _ _ _ _ => exact fun _ hw'u hφ ↦ h (hww'.trans hw'u) hφ
  | all _ _ _ => exact fun _ hw'u d hd ↦ h (hww'.trans hw'u) d hd
  | ex _ _ ih =>
    rcases h with ⟨d, hd, hφ⟩
    exact ⟨d, M.dom_mono hww' hd, ih hww' hφ⟩

/-- Coincidence lemma (`AiML.tex:274-278`): forcing of `φ` depends only on the restriction of `ρ`
to `φ.freeVars`. -/
theorem forces_congr_freeVars (M : ILStructure L W D) (w : W) {ρ₁ ρ₂ : Var → D}
    {φ : IFOLFormula L Var} (hρ : ∀ x ∈ φ.freeVars, ρ₁ x = ρ₂ x) :
    M.Forces w ρ₁ φ ↔ M.Forces w ρ₂ φ := by
  induction φ generalizing w ρ₁ ρ₂ with
  | atom P ts =>
    have hts : (fun j ↦ M.evalTerm ρ₁ (ts j)) = (fun j ↦ M.evalTerm ρ₂ (ts j)) := by
      ext j
      cases htj : ts j with
      | inl x =>
        exact hρ x (Set.mem_iUnion.mpr ⟨j, by simp [htj]⟩)
      | inr _ => rfl
    simp [hts]
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    exact and_congr
      (ih₁ w fun x hx ↦ hρ x (Or.inl hx))
      (ih₂ w fun x hx ↦ hρ x (Or.inr hx))
  | or _ _ ih₁ ih₂ =>
    exact or_congr
      (ih₁ w fun x hx ↦ hρ x (Or.inl hx))
      (ih₂ w fun x hx ↦ hρ x (Or.inr hx))
  | imp _ _ ih₁ ih₂ =>
    exact forall_congr' fun w' ↦ imp_congr_right fun _ ↦ imp_congr
      (ih₁ w' fun x hx ↦ hρ x (Or.inl hx))
      (ih₂ w' fun x hx ↦ hρ x (Or.inr hx))
  | all x _ ih =>
    refine forall_congr' fun w' ↦ imp_congr_right fun _ ↦ forall_congr' fun d ↦
      imp_congr_right fun _ ↦ ih w' fun y hy ↦ ?_
    classical
    by_cases hyx : y = x
    · simp [hyx]
    · simp [updateAssign_of_ne _ _ hyx, hρ y ⟨hy, hyx⟩]
  | ex x _ ih =>
    refine exists_congr fun d ↦ and_congr_right fun _ ↦ ih w fun y hy ↦ ?_
    classical
    by_cases hyx : y = x
    · simp [hyx]
    · simp [updateAssign_of_ne _ _ hyx, hρ y ⟨hy, hyx⟩]

/-- Single-variable forcing $\mathfrak{M}, w \Vdash^{[x := d]} \varphi$ (`AiML.tex:277-278`):
forcing `φ` under assignments mapping `x` to `d` (specifically `updateAssign (fun _ ↦ d) x d`). -/
noncomputable def ForcesAt1 (M : ILStructure L W D) (w : W) (x : Var) (d : D)
    (φ : IFOLFormula L Var) : Prop :=
  M.Forces w (updateAssign (fun _ ↦ d) x d) φ

lemma forcesAt1_def (M : ILStructure L W D) (w : W) (x : Var) (d : D)
    (φ : IFOLFormula L Var) :
    M.ForcesAt1 w x d φ = M.Forces w (updateAssign (fun _ ↦ d) x d) φ := by rfl

@[simp, grind =]
theorem forcesAt1_eq_forces_const (M : ILStructure L W D) (w : W) (x : Var) (d : D)
    (φ : IFOLFormula L Var) :
    M.ForcesAt1 w x d φ ↔ M.Forces w (fun _ ↦ d) φ := by
  have heq : updateAssign (fun _ : Var ↦ d) x d = (fun _ : Var ↦ d) := by
    classical
    ext y
    by_cases hyx : y = x <;> simp [updateAssign, hyx]
  rw [M.forcesAt1_def, heq]

/-- When `φ.freeVars ⊆ {x}`, `M.ForcesAt1 w x d φ` agrees with `M.Forces w ρ φ` for every
assignment `ρ` mapping `x` to `d`. -/
theorem forces_eq_forcesAt1_of_freeVars_subset {M : ILStructure L W D} {w : W} {ρ : Var → D}
    {x : Var} {d : D} {φ : IFOLFormula L Var} (hfree : φ.freeVars ⊆ {x}) (hρ : ρ x = d) :
    M.Forces w ρ φ ↔ M.ForcesAt1 w x d φ := by
  rw [forcesAt1_eq_forces_const]
  exact M.forces_congr_freeVars w fun y hy ↦ by
    have hyx : y = x := Set.mem_singleton_iff.mp (hfree hy)
    subst hyx
    exact hρ

theorem ForcesAt1.mono {M : ILStructure L W D} {w w' : W} (hww' : w ≤ w') {x : Var} {d : D}
    {φ : IFOLFormula L Var} (h : M.ForcesAt1 w x d φ) : M.ForcesAt1 w' x d φ :=
  Forces.mono hww' h

end Semantics

end ILStructure

/-! ### Consecutions, Separation, and Refutation -/

/-- A *consecution* $\langle \Gamma : \Delta \rangle$ (`AiML.tex:291-296`) consisting of an
antecedent formula set `ant` ($\Gamma$) and a succedent formula set `succ` ($\Delta$). -/
@[ext]
structure Consecution (L : Language.{u, v}) (Var : Type z) : Type (max u v z) where
  /-- Antecedent formula set $\Gamma \subseteq \mathcal{L}$. -/
  ant : Set (IFOLFormula L Var)
  /-- Succedent formula set $\Delta \subseteq \mathcal{L}$. -/
  succ : Set (IFOLFormula L Var)

namespace Consecution

variable {L : Language.{u, v}} {Var : Type z}

/-- `C'` is a subconsecution of `C` if `C'.ant ⊆ C.ant` and `C'.succ ⊆ C.succ`. -/
def IsSubconsecution (C' C : Consecution L Var) : Prop :=
  C'.ant ⊆ C.ant ∧ C'.succ ⊆ C.succ

lemma isSubconsecution_def (C' C : Consecution L Var) :
    C'.IsSubconsecution C = (C'.ant ⊆ C.ant ∧ C'.succ ⊆ C.succ) := by rfl

@[simp, grind =]
theorem isSubconsecution_iff {C' C : Consecution L Var} :
    C'.IsSubconsecution C ↔ C'.ant ⊆ C.ant ∧ C'.succ ⊆ C.succ := by rfl

/-- `C'` is a *finite subconsecution* of `C` if `C'` is a subconsecution with both `C'.ant` and
`C'.succ` finite (`AiML.tex:293-295`). -/
def IsFiniteSubconsecution (C' C : Consecution L Var) : Prop :=
  C'.IsSubconsecution C ∧ C'.ant.Finite ∧ C'.succ.Finite

lemma isFiniteSubconsecution_def (C' C : Consecution L Var) :
    C'.IsFiniteSubconsecution C = (C'.IsSubconsecution C ∧ C'.ant.Finite ∧ C'.succ.Finite) := by
  rfl

@[simp, grind =]
theorem isFiniteSubconsecution_iff {C' C : Consecution L Var} :
    C'.IsFiniteSubconsecution C ↔
      (C'.ant ⊆ C.ant ∧ C'.succ ⊆ C.succ) ∧ C'.ant.Finite ∧ C'.succ.Finite := by rfl

/-- All free variables occurring in `C.ant ∪ C.succ` belong to `S` (`AiML.tex:295-296`). -/
def HasFreeVarsIn (C : Consecution L Var) (S : Set Var) : Prop :=
  ∀ φ ∈ C.ant ∪ C.succ, φ.freeVars ⊆ S

lemma hasFreeVarsIn_def (C : Consecution L Var) (S : Set Var) :
    C.HasFreeVarsIn S = ∀ φ ∈ C.ant ∪ C.succ, φ.freeVars ⊆ S := by rfl

@[simp, grind =]
theorem hasFreeVarsIn_iff {C : Consecution L Var} {S : Set Var} :
    C.HasFreeVarsIn S ↔ ∀ φ ∈ C.ant ∪ C.succ, φ.freeVars ⊆ S := by rfl

end Consecution

namespace ILStructure

section Separation

variable {L : Language.{u, v}} {Var : Type z} {W : Type w} [PartialOrder W] {D : Type d}

/-- World `w` and assignment `ρ` *separate* consecution $\langle \Gamma : \Delta \rangle$
(Definition 2.6, `AiML.tex:298-304`) if `w` forces every formula of `Γ` and
refutes every formula of `Δ` under `ρ`. -/
def Separates (M : ILStructure L W D) (w : W) (ρ : Var → D)
    (Γ Δ : Set (IFOLFormula L Var)) : Prop :=
  (∀ φ ∈ Γ, M.Forces w ρ φ) ∧ (∀ ψ ∈ Δ, ¬ M.Forces w ρ ψ)

lemma separates_def (M : ILStructure L W D) (w : W) (ρ : Var → D)
    (Γ Δ : Set (IFOLFormula L Var)) :
    M.Separates w ρ Γ Δ = ((∀ φ ∈ Γ, M.Forces w ρ φ) ∧ (∀ ψ ∈ Δ, ¬ M.Forces w ρ ψ)) := by rfl

@[simp, grind =]
theorem separates_iff {M : ILStructure L W D} {w : W} {ρ : Var → D}
    {Γ Δ : Set (IFOLFormula L Var)} :
    M.Separates w ρ Γ Δ ↔ (∀ φ ∈ Γ, M.Forces w ρ φ) ∧ (∀ ψ ∈ Δ, ¬ M.Forces w ρ ψ) := by rfl

theorem Separates.mono_sets {M : ILStructure L W D} {w : W} {ρ : Var → D}
    {Γ' Γ Δ' Δ : Set (IFOLFormula L Var)} (hΓ : Γ' ⊆ Γ) (hΔ : Δ' ⊆ Δ)
    (h : M.Separates w ρ Γ Δ) : M.Separates w ρ Γ' Δ' :=
  ⟨fun φ hφ ↦ h.1 φ (hΓ hφ), fun ψ hψ ↦ h.2 ψ (hΔ hψ)⟩

/-- Consecution $\langle \Gamma : \Delta \rangle$ is *separable* in `U : Set W` if some `w ∈ U`
and assignment `ρ : Var → D` separate `Γ` and `Δ` (`AiML.tex:305-307`). -/
def SeparableIn (M : ILStructure L W D) (U : Set W) (Γ Δ : Set (IFOLFormula L Var)) : Prop :=
  ∃ w ∈ U, ∃ ρ : Var → D, M.Separates w ρ Γ Δ

lemma separableIn_def (M : ILStructure L W D) (U : Set W) (Γ Δ : Set (IFOLFormula L Var)) :
    M.SeparableIn U Γ Δ = (∃ w ∈ U, ∃ ρ : Var → D, M.Separates w ρ Γ Δ) := by rfl

@[simp, grind =]
theorem separableIn_iff {M : ILStructure L W D} {U : Set W} {Γ Δ : Set (IFOLFormula L Var)} :
    M.SeparableIn U Γ Δ ↔ ∃ w ∈ U, ∃ ρ : Var → D, M.Separates w ρ Γ Δ := by rfl

/-- Consecution $\langle \Gamma : \Delta \rangle$ is *finitely separable* in `U : Set W` if every
finite subconsecution is separable in `U` (`AiML.tex:308-310`). -/
def FinitelySeparableIn (M : ILStructure L W D) (U : Set W)
    (Γ Δ : Set (IFOLFormula L Var)) : Prop :=
  ∀ ⦃Γ' Δ' : Set (IFOLFormula L Var)⦄,
    Γ' ⊆ Γ → Δ' ⊆ Δ → Γ'.Finite → Δ'.Finite → M.SeparableIn U Γ' Δ'

lemma finitelySeparableIn_def (M : ILStructure L W D) (U : Set W)
    (Γ Δ : Set (IFOLFormula L Var)) :
    M.FinitelySeparableIn U Γ Δ =
      (∀ ⦃Γ' Δ' : Set (IFOLFormula L Var)⦄,
        Γ' ⊆ Γ → Δ' ⊆ Δ → Γ'.Finite → Δ'.Finite → M.SeparableIn U Γ' Δ') := by rfl

theorem finitelySeparableIn_iff {M : ILStructure L W D} {U : Set W}
    {Γ Δ : Set (IFOLFormula L Var)} :
    M.FinitelySeparableIn U Γ Δ ↔
      ∀ ⦃Γ' Δ' : Set (IFOLFormula L Var)⦄,
        Γ' ⊆ Γ → Δ' ⊆ Δ → Γ'.Finite → Δ'.Finite → M.SeparableIn U Γ' Δ' := by rfl

/-- Formula set `Ω` is *satisfied* at `w` under `ρ` (`AiML.tex:312`). -/
def SatisfiesSet (M : ILStructure L W D) (w : W) (ρ : Var → D)
    (Ω : Set (IFOLFormula L Var)) : Prop :=
  M.Separates w ρ Ω ∅

@[simp, grind =]
theorem satisfiesSet_iff {M : ILStructure L W D} {w : W} {ρ : Var → D}
    {Ω : Set (IFOLFormula L Var)} :
    M.SatisfiesSet w ρ Ω ↔ ∀ φ ∈ Ω, M.Forces w ρ φ := by
  simp [SatisfiesSet]

/-- Formula set `Ω` is *refuted* at `w` under `ρ` (`AiML.tex:314-315`). -/
def RefutesSet (M : ILStructure L W D) (w : W) (ρ : Var → D)
    (Ω : Set (IFOLFormula L Var)) : Prop :=
  M.Separates w ρ ∅ Ω

@[simp, grind =]
theorem refutesSet_iff {M : ILStructure L W D} {w : W} {ρ : Var → D}
    {Ω : Set (IFOLFormula L Var)} :
    M.RefutesSet w ρ Ω ↔ ∀ ψ ∈ Ω, ¬ M.Forces w ρ ψ := by
  simp [RefutesSet]

/-- Formula set `Ω` is *satisfiable* in `U : Set W` (`AiML.tex:312-313`). -/
def SatisfiableIn (M : ILStructure L W D) (U : Set W) (Ω : Set (IFOLFormula L Var)) : Prop :=
  M.SeparableIn U Ω ∅

@[simp, grind =]
theorem satisfiableIn_iff {M : ILStructure L W D} {U : Set W} {Ω : Set (IFOLFormula L Var)} :
    M.SatisfiableIn U Ω ↔ ∃ w ∈ U, ∃ ρ : Var → D, ∀ φ ∈ Ω, M.Forces w ρ φ := by
  simp [SatisfiableIn]

/-- Formula set `Ω` is *finitely satisfiable* in `U : Set W` (`AiML.tex:312-313`). -/
def FinitelySatisfiableIn (M : ILStructure L W D) (U : Set W)
    (Ω : Set (IFOLFormula L Var)) : Prop :=
  M.FinitelySeparableIn U Ω ∅

theorem finitelySatisfiableIn_iff {M : ILStructure L W D} {U : Set W}
    {Ω : Set (IFOLFormula L Var)} :
    M.FinitelySatisfiableIn U Ω ↔
      ∀ ⦃Ω' : Set (IFOLFormula L Var)⦄, Ω' ⊆ Ω → Ω'.Finite → M.SatisfiableIn U Ω' := by
  refine ⟨fun h Ω' hΩ' hfin ↦ h hΩ' (Set.empty_subset _) hfin Set.finite_empty,
    fun h Γ' Δ' hΓ' hΔ' hΓfin _ ↦ ?_⟩
  have hΔ'eq : Δ' = ∅ := Set.eq_empty_of_subset hΔ' rfl
  subst hΔ'eq
  exact h hΓ' hΓfin

/-- World-local one-variable separation of $\langle \Gamma : \Delta \rangle$ at `w : W` and
individual `d ∈ M.dom w` under `[x := d]`. -/
def SeparatesAt1 (M : ILStructure L W D) (w : W) (x : Var) (d : D)
    (Γ Δ : Set (IFOLFormula L Var)) : Prop :=
  d ∈ M.dom w ∧ (∀ φ ∈ Γ, M.ForcesAt1 w x d φ) ∧ (∀ ψ ∈ Δ, ¬ M.ForcesAt1 w x d ψ)

@[simp, grind =]
theorem separatesAt1_iff {M : ILStructure L W D} {w : W} {x : Var} {d : D}
    {Γ Δ : Set (IFOLFormula L Var)} :
    M.SeparatesAt1 w x d Γ Δ ↔
      d ∈ M.dom w ∧ (∀ φ ∈ Γ, M.ForcesAt1 w x d φ) ∧ (∀ ψ ∈ Δ, ¬ M.ForcesAt1 w x d ψ) := by
  rfl

end Separation

/-! ### Constant Expansions $\mathcal{L}_A$ and $(\mathfrak{M})_A$ (`AiML.tex:1011-1017`) -/

section WithConstants

variable {L : Language.{u, v}} {Var : Type z} {W : Type w} [PartialOrder W] {D : Type d}

/-- Expand `M : ILStructure L W D` to `L[[P]]` by interpreting each added parameter symbol `p : P`
as `param p : D`. -/
def withParams {P : Type p} (M : ILStructure L W D) (param : P → D) :
    ILStructure (L[[P]]) W D where
  nonempty_worlds := M.nonempty_worlds
  dom := M.dom
  dom_nonempty := M.dom_nonempty
  dom_mono := M.dom_mono
  exists_mem_dom := M.exists_mem_dom
  constMap := Sum.elim M.constMap param
  relMap w {_} R := match R with
    | Sum.inl P' => M.relMap w P'
    | Sum.inr e => Empty.elim e
  relMap_subset_dom w {_} R := match R with
    | Sum.inl P' => M.relMap_subset_dom w P'
    | Sum.inr e => Empty.elim e
  relMap_mono {_ _} hww' {_} R := match R with
    | Sum.inl P' => M.relMap_mono hww' P'
    | Sum.inr e => Empty.elim e

@[simp, grind =]
theorem withParams_dom {P : Type p} (M : ILStructure L W D) (param : P → D) :
    (M.withParams param).dom = M.dom := by rfl

theorem withParams_constMap_inl {P : Type p} (M : ILStructure L W D) (param : P → D)
    (c : L.Constants) :
    (M.withParams param).constMap ((L.lhomWithConstants P).onFunction c) = M.constMap c := by rfl

@[simp, grind =]
theorem withParams_constMap_con {P : Type p} (M : ILStructure L W D) (param : P → D) (a : P) :
    (M.withParams param).constMap (L.con a) = param a := by rfl

theorem withParams_relMap_inl {P : Type p} (M : ILStructure L W D) (param : P → D) (w : W)
    {n : ℕ} (R : L.Relations n) :
    (M.withParams param).relMap w ((L.lhomWithConstants P).onRelation R) = M.relMap w R := by rfl

/-- Constant expansion $(\mathfrak{M})_A$ (`AiML.tex:1011-1017`) interpreting each added constant
$\underline{a}$ (`a : A`) as `a.1 : D`. -/
def withConstants (M : ILStructure L W D) (A : Set D) : ILStructure (L[[A]]) W D :=
  M.withParams Subtype.val

lemma withConstants_def (M : ILStructure L W D) (A : Set D) :
    M.withConstants A = M.withParams Subtype.val := by rfl

@[simp, grind =]
theorem withConstants_dom (M : ILStructure L W D) (A : Set D) :
    (M.withConstants A).dom = M.dom := by rfl

@[simp, grind =]
theorem evalTerm_liftTermWithParams {P : Type p} (M : ILStructure L W D) (param : P → D)
    (ρ : Var → D) (t : IFOLTerm L Var) :
    (M.withParams param).evalTerm ρ (IFOLFormula.liftTermWithParams P t) = M.evalTerm ρ t := by
  cases t with
  | inl _ => rfl
  | inr c => exact M.withParams_constMap_inl param c

/-- Forcing a lifted `L`-formula in `M.withParams param` coincides with forcing in `M`. -/
@[simp, grind =]
theorem forces_liftWithParams_iff {P : Type p} (M : ILStructure L W D) (param : P → D)
    (w : W) (ρ : Var → D) (φ : IFOLFormula L Var) :
    (M.withParams param).Forces w ρ (φ.liftWithParams P) ↔ M.Forces w ρ φ := by
  induction φ generalizing w ρ with
  | atom R ts =>
    rw [IFOLFormula.liftWithParams_atom, forces_atom, forces_atom, withParams_relMap_inl]
    simp only [evalTerm_liftTermWithParams]
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [*]
  | all _ _ ih | ex _ _ ih => simp [*]

/-- Substituting `L.con a` for `x` in `φ : IFOLFormula (L[[P]]) Var` agrees semantically with
updating the assignment at `x` to `param a`. -/
@[simp, grind =]
theorem forces_substVarToParam_iff {P : Type p} (M : ILStructure L W D) (param : P → D)
    (w : W) (ρ : Var → D) (x : Var) (a : P) (φ : IFOLFormula (L[[P]]) Var) :
    (M.withParams param).Forces w ρ (φ.substVarToParam x a) ↔
      (M.withParams param).Forces w (updateAssign ρ x (param a)) φ := by
  classical
  induction φ generalizing w ρ with
  | atom R ts =>
    have hts :
        (fun j ↦ (M.withParams param).evalTerm ρ (IFOLFormula.substTermVarToParam x a (ts j))) =
          (fun j ↦ (M.withParams param).evalTerm (updateAssign ρ x (param a)) (ts j)) := by
      ext j
      cases htj : ts j with
      | inl y =>
        by_cases hyx : y = x
        · subst hyx
          simp [IFOLFormula.substTermVarToParam]
        · simp [IFOLFormula.substTermVarToParam, hyx]
      | inr c => rfl
    simp [IFOLFormula.substVarToParam, hts]
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    simp only [IFOLFormula.substVarToParam, forces_and]
    exact and_congr (ih₁ w ρ) (ih₂ w ρ)
  | or _ _ ih₁ ih₂ =>
    simp only [IFOLFormula.substVarToParam, forces_or]
    exact or_congr (ih₁ w ρ) (ih₂ w ρ)
  | imp _ _ ih₁ ih₂ =>
    simp only [IFOLFormula.substVarToParam, forces_imp]
    exact forall_congr' fun w' ↦ imp_congr_right fun _ ↦ imp_congr (ih₁ w' ρ) (ih₂ w' ρ)
  | all y ψ ih =>
    by_cases hyx : y = x
    · subst hyx
      simp only [IFOLFormula.substVarToParam, ↓reduceIte, forces_all, updateAssign_idem]
    · simp only [IFOLFormula.substVarToParam, ite_eq_right_iff.mpr fun h ↦ (hyx h).elim,
        forces_all]
      refine forall_congr' fun w' ↦ imp_congr_right fun _ ↦ forall_congr' fun d ↦
        imp_congr_right fun _ ↦ ?_
      rw [ih w' (updateAssign ρ y d), updateAssign_comm ρ (Ne.symm hyx) (param a) d]
  | ex y ψ ih =>
    by_cases hyx : y = x
    · subst hyx
      simp only [IFOLFormula.substVarToParam, ↓reduceIte, forces_ex, updateAssign_idem]
    · simp only [IFOLFormula.substVarToParam, ite_eq_right_iff.mpr fun h ↦ (hyx h).elim,
        forces_ex]
      refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
      rw [ih w (updateAssign ρ y d), updateAssign_comm ρ (Ne.symm hyx) (param a) d]

end WithConstants

end ILStructure

/-! ### Semantic Consequence and Logical Equivalence (`AiML.tex:909-917`) -/

/-- Semantic consequence $\Gamma \models \Delta$ (`AiML.tex:909-915`): across all `\IL`-structures
$\mathfrak{M}$, worlds $w$, and assignments $\rho : \mathrm{Var} \to D_{\mathfrak{M}}$, no
$(w, \rho)$ separates $\langle \Gamma : \Delta \rangle$. -/
def Entails {L : Language.{u, v}} {Var : Type z}
    (Γ Δ : Set (IFOLFormula L Var)) : Prop :=
  ∀ ⦃W D : Type (max u v z w)⦄ [PartialOrder W] (M : ILStructure L W D) (u : W) (ρ : Var → D),
    ¬ M.Separates u ρ Γ Δ

lemma entails_def {L : Language.{u, v}} {Var : Type z} (Γ Δ : Set (IFOLFormula L Var)) :
    Entails.{u, v, z, w} Γ Δ =
      ∀ ⦃W D : Type (max u v z w)⦄ [PartialOrder W] (M : ILStructure L W D) (u : W) (ρ : Var → D),
        ¬ M.Separates u ρ Γ Δ := by rfl

/-- Two formulas `φ` and `ψ` are *logically equivalent* (`AiML.tex:916-917`) if `{φ} ⊨ {ψ}` and
`{ψ} ⊨ {φ}` across all `\IL`-structures, worlds, and assignments
$\rho : \mathrm{Var} \to D_{\mathfrak{M}}$. -/
def LogicallyEquivalent {L : Language.{u, v}} {Var : Type z}
    (φ ψ : IFOLFormula L Var) : Prop :=
  Entails.{u, v, z, w} {φ} {ψ} ∧ Entails.{u, v, z, w} {ψ} {φ}

lemma logicallyEquivalent_def {L : Language.{u, v}} {Var : Type z}
    (φ ψ : IFOLFormula L Var) :
    LogicallyEquivalent.{u, v, z, w} φ ψ =
      (Entails.{u, v, z, w} {φ} {ψ} ∧ Entails.{u, v, z, w} {ψ} {φ}) := by rfl

theorem logicallyEquivalent_iff {L : Language.{u, v}} {Var : Type z}
    {φ ψ : IFOLFormula L Var} :
    LogicallyEquivalent.{u, v, z, w} φ ψ ↔
      ∀ ⦃W D : Type (max u v z w)⦄ [PartialOrder W] (M : ILStructure L W D) (u : W) (ρ : Var → D),
        M.Forces u ρ φ ↔ M.Forces u ρ ψ := by
  classical
  simp only [LogicallyEquivalent, Entails, ILStructure.separates_iff, Set.mem_singleton_iff,
    forall_eq, not_and, not_not]
  refine ⟨fun ⟨h₁, h₂⟩ W D _ M u ρ ↦ ⟨h₁ M u ρ, h₂ M u ρ⟩,
    fun h ↦ ⟨fun W D _ M u ρ ↦ (h M u ρ).mp, fun W D _ M u ρ ↦ (h M u ρ).mpr⟩⟩

/-- World-local one-variable consequence $\Gamma(x) \models_{\mathrm{loc}} \Delta(x)$ evaluating
free variable `x` strictly over individuals `d ∈ M.dom u` existing at world `u`. -/
def LocEntails1 {L : Language.{u, v}} {Var : Type z} (x : Var)
    (Γ Δ : Set (IFOLFormula L Var)) : Prop :=
  ∀ ⦃W D : Type (max u v z w)⦄ [PartialOrder W] (M : ILStructure L W D) (u : W) (d : D),
    ¬ M.SeparatesAt1 u x d Γ Δ

lemma locEntails1_def {L : Language.{u, v}} {Var : Type z} (x : Var)
    (Γ Δ : Set (IFOLFormula L Var)) :
    LocEntails1.{u, v, z, w} x Γ Δ =
      ∀ ⦃W D : Type (max u v z w)⦄ [PartialOrder W] (M : ILStructure L W D) (u : W) (d : D),
        ¬ M.SeparatesAt1 u x d Γ Δ := by rfl

/-- World-local one-variable logical equivalence of `φ(x)` and `ψ(x)`: for every `\IL`-structure
`M`, world `u`, and local individual `d ∈ M.dom u`, `M.ForcesAt1 u x d φ ↔ M.ForcesAt1 u x d ψ`. -/
def LocEquivalent1 {L : Language.{u, v}} {Var : Type z} (x : Var)
    (φ ψ : IFOLFormula L Var) : Prop :=
  LocEntails1.{u, v, z, w} x {φ} {ψ} ∧ LocEntails1.{u, v, z, w} x {ψ} {φ}

lemma locEquivalent1_def {L : Language.{u, v}} {Var : Type z} (x : Var)
    (φ ψ : IFOLFormula L Var) :
    LocEquivalent1.{u, v, z, w} x φ ψ =
      (LocEntails1.{u, v, z, w} x {φ} {ψ} ∧ LocEntails1.{u, v, z, w} x {ψ} {φ}) := by rfl

theorem locEquivalent1_iff {L : Language.{u, v}} {Var : Type z} {x : Var}
    {φ ψ : IFOLFormula L Var} :
    LocEquivalent1.{u, v, z, w} x φ ψ ↔
      ∀ ⦃W D : Type (max u v z w)⦄ [PartialOrder W] (M : ILStructure L W D) (u : W),
        ∀ d ∈ M.dom u, (M.ForcesAt1 u x d φ ↔ M.ForcesAt1 u x d ψ) := by
  classical
  simp only [LocEquivalent1, LocEntails1, ILStructure.separatesAt1_iff, Set.mem_singleton_iff,
    forall_eq, not_and, not_not]
  refine ⟨fun ⟨h₁, h₂⟩ W D _ M u d hd ↦ ⟨h₁ M u d hd, h₂ M u d hd⟩,
    fun h ↦ ⟨fun W D _ M u d hd ↦ (h M u d hd).mp, fun W D _ M u d hd ↦ (h M u d hd).mpr⟩⟩

theorem LogicallyEquivalent.locEquivalent1 {L : Language.{u, v}} {Var : Type z} {x : Var}
    {φ ψ : IFOLFormula L Var} (h : LogicallyEquivalent.{u, v, z, w} φ ψ) :
    LocEquivalent1.{u, v, z, w} x φ ψ := by
  rw [locEquivalent1_iff]
  intro W D _ M u d _
  rw [ILStructure.forcesAt1_eq_forces_const, ILStructure.forcesAt1_eq_forces_const]
  exact (logicallyEquivalent_iff.mp h) M u (fun _ ↦ d)

end Papers.arxiv_2606_31879
