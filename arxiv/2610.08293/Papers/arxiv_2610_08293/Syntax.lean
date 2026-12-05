module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Petrukhin, "On Three-Valued
   Dependence-Like Logics", arXiv:2610.08293 (v1), https://arxiv.org/abs/2610.08293, DOI:
   https://doi.org/10.12775/LLP.2026.016. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.MatrixLogic.Consequence
public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Data.Multiset.Basic

/-!
# Propositional Syntax and Subject-Matter Dependence Semantics

Formalizes the propositional language $\mathscr{L}$ with connectives $\neg, \wedge, \vee,
\rightarrow$ as a `FirstOrder.Language` term algebra `PropFormula P`, together with Epstein's
subject-matter semantics and its variable-inclusion specializations.

## Main declarations

- `Papers.arxiv_2610_08293.PropUnaryOp`, `Papers.arxiv_2610_08293.PropBinaryOp`,
  `Papers.arxiv_2610_08293.propLang`, `Papers.arxiv_2610_08293.PropFormula`: propositional
  signature and formulas with connectives `neg`, `and`, `or`, `imp`.
- `Papers.arxiv_2610_08293.PropFormula.size`, `Papers.arxiv_2610_08293.PropFormula.propRec`,
  `Papers.arxiv_2610_08293.PropFormula.propInduction`: formula complexity and structural recursion
  and induction principles.
- `Papers.arxiv_2610_08293.DepMode`, `Papers.arxiv_2610_08293.subjectMatter`,
  `Papers.arxiv_2610_08293.subjectMatterSet`, `Papers.arxiv_2610_08293.evalDep`,
  `Papers.arxiv_2610_08293.IsDepValid`: Epstein's subject-matter dependence semantics and
  $s$-validity.

## Source correspondence

- `Dependence.tex` (`arXiv:2610.08293v1`), Section 2:
  - Propositional alphabet $\langle \mathcal{P}, \wedge, \vee, \rightarrow, \neg \rangle$ and
    variable sets $\mathrm{var}(A)$, $\mathrm{var}(\Gamma)$.
  - Definition 2.1: topic assignment $s : \mathcal{P} \to \mathcal{P}(\mathcal{T})$,
    valuation $v_s : \mathcal{P} \to \{0, 1\}$, three implication clauses, and $s$-validity.
  - Variable-inclusion specialization $s(p) = \{p\}$ yielding
    $\mathrm{var}(B) \subseteq \mathrm{var}(A)$ and $\mathrm{var}(A) \subseteq \mathrm{var}(B)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_08293

open FirstOrder FirstOrder.Language

section Syntax

/-- Unary connectives of the propositional language $\mathscr{L}$ (negation $\neg$). -/
inductive PropUnaryOp : Type
  | neg : PropUnaryOp
  deriving DecidableEq

/-- Binary connectives of the propositional language $\mathscr{L}$ ($\wedge$, $\vee$,
$\rightarrow$). -/
inductive PropBinaryOp : Type
  | and : PropBinaryOp
  | or : PropBinaryOp
  | imp : PropBinaryOp
  deriving DecidableEq

/-- Algebraic signature of the propositional language $\mathscr{L}$ with unary $\neg$ and binary
$\wedge, \vee, \rightarrow$. -/
def propLang : FirstOrder.Language.{0, 0} where
  Functions
    | 1 => PropUnaryOp
    | 2 => PropBinaryOp
    | _ => Empty
  Relations _ := Empty

/-- `propLang` has no 0-ary function symbols (constants). -/
instance instIsEmptyPropLangZero : IsEmpty (propLang.Functions 0) :=
  inferInstanceAs (IsEmpty Empty)

/-- Propositional formulas over variable type `P`, represented as `propLang`-terms. -/
abbrev PropFormula (P : Type*) : Type _ :=
  propLang.Term P

namespace PropFormula

variable {P : Type*}

/-- Propositional variable atom `p`. -/
def var (p : P) : PropFormula P :=
  Term.var p

/-- Negation formula $\neg A$. -/
def neg (A : PropFormula P) : PropFormula P :=
  Term.func (L := propLang) (l := 1) PropUnaryOp.neg ![A]

/-- Conjunction formula $A \wedge B$. -/
def and (A B : PropFormula P) : PropFormula P :=
  Term.func (L := propLang) (l := 2) PropBinaryOp.and ![A, B]

/-- Disjunction formula $A \vee B$. -/
def or (A B : PropFormula P) : PropFormula P :=
  Term.func (L := propLang) (l := 2) PropBinaryOp.or ![A, B]

/-- Implication formula $A \rightarrow B$. -/
def imp (A B : PropFormula P) : PropFormula P :=
  Term.func (L := propLang) (l := 2) PropBinaryOp.imp ![A, B]

/-- Definitional expansion of `PropFormula.var`. -/
theorem var_def (p : P) : var p = Term.var p := rfl

/-- Definitional expansion of `PropFormula.neg`. -/
theorem neg_def (A : PropFormula P) :
    neg A = Term.func (L := propLang) (l := 1) PropUnaryOp.neg ![A] := rfl

/-- Definitional expansion of `PropFormula.and`. -/
theorem and_def (A B : PropFormula P) :
    and A B = Term.func (L := propLang) (l := 2) PropBinaryOp.and ![A, B] := rfl

/-- Definitional expansion of `PropFormula.or`. -/
theorem or_def (A B : PropFormula P) :
    or A B = Term.func (L := propLang) (l := 2) PropBinaryOp.or ![A, B] := rfl

/-- Definitional expansion of `PropFormula.imp`. -/
theorem imp_def (A B : PropFormula P) :
    imp A B = Term.func (L := propLang) (l := 2) PropBinaryOp.imp ![A, B] := rfl

/-- Variables are injective. -/
@[simp, grind =]
theorem var_inj {p q : P} : var p = var q ↔ p = q := by
  simp only [var_def, Term.var.injEq]

/-- Negation is injective. -/
@[simp, grind =]
theorem neg_inj {A B : PropFormula P} : neg A = neg B ↔ A = B := by
  constructor
  · intro h; injection h with _ _ hts; exact congrFun hts 0
  · rintro rfl; rfl

/-- Conjunction is injective. -/
@[simp, grind =]
theorem and_inj {A₁ B₁ A₂ B₂ : PropFormula P} :
    and A₁ B₁ = and A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · intro h; injection h with _ _ hts; exact ⟨congrFun hts 0, congrFun hts 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Disjunction is injective. -/
@[simp, grind =]
theorem or_inj {A₁ B₁ A₂ B₂ : PropFormula P} :
    or A₁ B₁ = or A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · intro h; injection h with _ _ hts; exact ⟨congrFun hts 0, congrFun hts 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Implication is injective. -/
@[simp, grind =]
theorem imp_inj {A₁ B₁ A₂ B₂ : PropFormula P} :
    imp A₁ B₁ = imp A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · intro h; injection h with _ _ hts; exact ⟨congrFun hts 0, congrFun hts 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Variables occurring in `var p`. -/
@[simp, grind =]
theorem vars_var (p : P) : (var p).vars = {p} := by
  simp only [var_def, Term.vars_var]

/-- Variables occurring in `neg A`. -/
@[simp, grind =]
theorem vars_neg (A : PropFormula P) : (neg A).vars = A.vars := by
  rw [neg_def]
  erw [Term.vars_func]
  ext x
  simp only [Set.mem_iUnion, Fin.exists_fin_one, Fin.isValue, Matrix.cons_val_zero]

/-- Variables occurring in `and A B`. -/
@[simp, grind =]
theorem vars_and (A B : PropFormula P) : (and A B).vars = A.vars ∪ B.vars := by
  rw [and_def]
  erw [Term.vars_func]
  ext x
  simp only [Set.mem_iUnion, Fin.exists_fin_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_union]

/-- Variables occurring in `or A B`. -/
@[simp, grind =]
theorem vars_or (A B : PropFormula P) : (or A B).vars = A.vars ∪ B.vars := by
  rw [or_def]
  erw [Term.vars_func]
  ext x
  simp only [Set.mem_iUnion, Fin.exists_fin_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_union]

/-- Variables occurring in `imp A B`. -/
@[simp, grind =]
theorem vars_imp (A B : PropFormula P) : (imp A B).vars = A.vars ∪ B.vars := by
  rw [imp_def]
  erw [Term.vars_func]
  ext x
  simp only [Set.mem_iUnion, Fin.exists_fin_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_union]

/-- Variable set of a set of formulas
$\mathrm{var}(\Gamma) = \bigcup_{A \in \Gamma} \mathrm{var}(A)$. -/
def setVars (Γ : Set (PropFormula P)) : Set P :=
  ⋃ A ∈ Γ, A.vars

/-- Definitional expansion of `PropFormula.setVars`. -/
theorem setVars_def (Γ : Set (PropFormula P)) : setVars Γ = ⋃ A ∈ Γ, A.vars := rfl

/-- Membership in `setVars Γ`. -/
@[simp, grind =]
theorem mem_setVars_iff {Γ : Set (PropFormula P)} {p : P} :
    p ∈ setVars Γ ↔ ∃ A ∈ Γ, p ∈ A.vars := by
  simp only [setVars_def, Set.mem_iUnion, exists_prop]

/-- Structural recursion principle on `PropFormula P` with the five standard propositional cases.
-/
def propRec {motive : PropFormula P → Sort*}
    (hvar : ∀ p : P, motive (var p))
    (hneg : ∀ A : PropFormula P, motive A → motive (neg A))
    (hand : ∀ A B : PropFormula P, motive A → motive B → motive (and A B))
    (hor : ∀ A B : PropFormula P, motive A → motive B → motive (or A B))
    (himp : ∀ A B : PropFormula P, motive A → motive B → motive (imp A B)) :
    ∀ A : PropFormula P, motive A
  | .var p => hvar p
  | .func (l := 0) f _ => Empty.elim f
  | .func (l := 1) PropUnaryOp.neg ts =>
    have hts : ![ts 0] = ts := funext fun i ↦ by fin_cases i; rfl
    hts ▸ hneg (ts 0) (propRec hvar hneg hand hor himp (ts 0))
  | .func (l := 2) PropBinaryOp.and ts =>
    have hts : ![ts 0, ts 1] = ts := funext fun i ↦ by fin_cases i <;> rfl
    hts ▸ hand (ts 0) (ts 1)
      (propRec hvar hneg hand hor himp (ts 0)) (propRec hvar hneg hand hor himp (ts 1))
  | .func (l := 2) PropBinaryOp.or ts =>
    have hts : ![ts 0, ts 1] = ts := funext fun i ↦ by fin_cases i <;> rfl
    hts ▸ hor (ts 0) (ts 1)
      (propRec hvar hneg hand hor himp (ts 0)) (propRec hvar hneg hand hor himp (ts 1))
  | .func (l := 2) PropBinaryOp.imp ts =>
    have hts : ![ts 0, ts 1] = ts := funext fun i ↦ by fin_cases i <;> rfl
    hts ▸ himp (ts 0) (ts 1)
      (propRec hvar hneg hand hor himp (ts 0)) (propRec hvar hneg hand hor himp (ts 1))
  | .func (l := _ + 3) f _ => Empty.elim f

/-- Reduction of `propRec` on `var p`. -/
@[simp, grind =]
theorem propRec_var {motive : PropFormula P → Sort*}
    (hvar : ∀ p : P, motive (var p))
    (hneg : ∀ A : PropFormula P, motive A → motive (neg A))
    (hand : ∀ A B : PropFormula P, motive A → motive B → motive (and A B))
    (hor : ∀ A B : PropFormula P, motive A → motive B → motive (or A B))
    (himp : ∀ A B : PropFormula P, motive A → motive B → motive (imp A B))
    (p : P) :
    propRec hvar hneg hand hor himp (var p) = hvar p := rfl

/-- Reduction of `propRec` on `neg A`. -/
@[simp, grind =]
theorem propRec_neg {motive : PropFormula P → Sort*}
    (hvar : ∀ p : P, motive (var p))
    (hneg : ∀ A : PropFormula P, motive A → motive (neg A))
    (hand : ∀ A B : PropFormula P, motive A → motive B → motive (and A B))
    (hor : ∀ A B : PropFormula P, motive A → motive B → motive (or A B))
    (himp : ∀ A B : PropFormula P, motive A → motive B → motive (imp A B))
    (A : PropFormula P) :
    propRec hvar hneg hand hor himp (neg A) =
      hneg A (propRec hvar hneg hand hor himp A) := rfl

/-- Reduction of `propRec` on `and A B`. -/
@[simp, grind =]
theorem propRec_and {motive : PropFormula P → Sort*}
    (hvar : ∀ p : P, motive (var p))
    (hneg : ∀ A : PropFormula P, motive A → motive (neg A))
    (hand : ∀ A B : PropFormula P, motive A → motive B → motive (and A B))
    (hor : ∀ A B : PropFormula P, motive A → motive B → motive (or A B))
    (himp : ∀ A B : PropFormula P, motive A → motive B → motive (imp A B))
    (A B : PropFormula P) :
    propRec hvar hneg hand hor himp (and A B) =
      hand A B (propRec hvar hneg hand hor himp A) (propRec hvar hneg hand hor himp B) := rfl

/-- Reduction of `propRec` on `or A B`. -/
@[simp, grind =]
theorem propRec_or {motive : PropFormula P → Sort*}
    (hvar : ∀ p : P, motive (var p))
    (hneg : ∀ A : PropFormula P, motive A → motive (neg A))
    (hand : ∀ A B : PropFormula P, motive A → motive B → motive (and A B))
    (hor : ∀ A B : PropFormula P, motive A → motive B → motive (or A B))
    (himp : ∀ A B : PropFormula P, motive A → motive B → motive (imp A B))
    (A B : PropFormula P) :
    propRec hvar hneg hand hor himp (or A B) =
      hor A B (propRec hvar hneg hand hor himp A) (propRec hvar hneg hand hor himp B) := rfl

/-- Reduction of `propRec` on `imp A B`. -/
@[simp, grind =]
theorem propRec_imp {motive : PropFormula P → Sort*}
    (hvar : ∀ p : P, motive (var p))
    (hneg : ∀ A : PropFormula P, motive A → motive (neg A))
    (hand : ∀ A B : PropFormula P, motive A → motive B → motive (and A B))
    (hor : ∀ A B : PropFormula P, motive A → motive B → motive (or A B))
    (himp : ∀ A B : PropFormula P, motive A → motive B → motive (imp A B))
    (A B : PropFormula P) :
    propRec hvar hneg hand hor himp (imp A B) =
      himp A B (propRec hvar hneg hand hor himp A) (propRec hvar hneg hand hor himp B) := rfl

/-- Structural induction principle on `PropFormula P`. -/
theorem propInduction {motive : PropFormula P → Prop}
    (hvar : ∀ p : P, motive (var p))
    (hneg : ∀ A : PropFormula P, motive A → motive (neg A))
    (hand : ∀ A B : PropFormula P, motive A → motive B → motive (and A B))
    (hor : ∀ A B : PropFormula P, motive A → motive B → motive (or A B))
    (himp : ∀ A B : PropFormula P, motive A → motive B → motive (imp A B))
    (A : PropFormula P) : motive A :=
  propRec hvar hneg hand hor himp A

/-- Syntactic complexity (symbol count) of a propositional formula. -/
def size : PropFormula P → ℕ
  | .var _ => 1
  | .func (l := 0) f _ => Empty.elim f
  | .func (l := 1) _ ts => size (ts 0) + 1
  | .func (l := 2) _ ts => size (ts 0) + size (ts 1) + 1
  | .func (l := _ + 3) f _ => Empty.elim f

/-- Size of a propositional variable is `1`. -/
@[simp, grind =]
theorem size_var (p : P) : (var p).size = 1 := rfl

/-- Size of a negation `neg A` is `A.size + 1`. -/
@[simp, grind =]
theorem size_neg (A : PropFormula P) : (neg A).size = A.size + 1 := rfl

/-- Size of a conjunction `and A B` is `A.size + B.size + 1`. -/
@[simp, grind =]
theorem size_and (A B : PropFormula P) : (and A B).size = A.size + B.size + 1 := rfl

/-- Size of a disjunction `or A B` is `A.size + B.size + 1`. -/
@[simp, grind =]
theorem size_or (A B : PropFormula P) : (or A B).size = A.size + B.size + 1 := rfl

/-- Size of an implication `imp A B` is `A.size + B.size + 1`. -/
@[simp, grind =]
theorem size_imp (A B : PropFormula P) : (imp A B).size = A.size + B.size + 1 := rfl

/-- Every propositional formula has positive size (`1 ≤ A.size`). -/
theorem one_le_size (A : PropFormula P) : 1 ≤ A.size := by
  induction A using propInduction with
  | hvar _ => simp only [size_var, le_refl]
  | hneg _ _ => simp only [size_neg]; omega
  | hand _ _ _ _ => simp only [size_and]; omega
  | hor _ _ _ _ => simp only [size_or]; omega
  | himp _ _ _ _ => simp only [size_imp]; omega

end PropFormula

end Syntax

section DependenceSemantics

variable {P T : Type*}

/-- The three subject-matter inclusion conditions for implication in Epstein's dependence
semantics:
1. `subLeft`: $s(B) \subseteq s(A)$ (Epstein's original condition),
2. `subRight`: $s(A) \subseteq s(B)$ (converse dependence condition),
3. `eq`: $s(A) = s(B)$ (equality of subject matters). -/
inductive DepMode : Type
  | subLeft : DepMode
  | subRight : DepMode
  | eq : DepMode
  deriving DecidableEq

/-- Subject-matter relation between `s(A)` and `s(B)` corresponding to each `DepMode`. -/
def DepMode.rel (mode : DepMode) (sA sB : Set T) : Prop :=
  match mode with
  | .subLeft => sB ⊆ sA
  | .subRight => sA ⊆ sB
  | .eq => sA = sB

/-- Definitional expansion of `DepMode.rel`. -/
theorem DepMode.rel_def (mode : DepMode) (sA sB : Set T) :
    mode.rel sA sB = match mode with
      | .subLeft => sB ⊆ sA
      | .subRight => sA ⊆ sB
      | .eq => sA = sB := rfl

/-- Subject-matter assignment $s(A) = \bigcup_{p \in \mathrm{var}(A)} s(p)$ of a formula. -/
def subjectMatter (s : P → Set T) (A : PropFormula P) : Set T :=
  ⋃ p ∈ A.vars, s p

/-- Definitional expansion of `subjectMatter`. -/
theorem subjectMatter_def (s : P → Set T) (A : PropFormula P) :
    subjectMatter s A = ⋃ p ∈ A.vars, s p := rfl

/-- Subject-matter assignment on a variable is `s p`. -/
@[simp, grind =]
theorem subjectMatter_var (s : P → Set T) (p : P) :
    subjectMatter s (PropFormula.var p) = s p := by
  simp only [subjectMatter_def, PropFormula.vars_var, Set.mem_singleton_iff,
    Set.iUnion_iUnion_eq_left]

/-- Subject-matter assignment is invariant under negation. -/
@[simp, grind =]
theorem subjectMatter_neg (s : P → Set T) (A : PropFormula P) :
    subjectMatter s (PropFormula.neg A) = subjectMatter s A := by
  simp only [subjectMatter_def, PropFormula.vars_neg]

/-- Subject-matter assignment distributes over conjunction as union. -/
@[simp, grind =]
theorem subjectMatter_and (s : P → Set T) (A B : PropFormula P) :
    subjectMatter s (PropFormula.and A B) = subjectMatter s A ∪ subjectMatter s B := by
  ext t
  simp only [subjectMatter_def, PropFormula.vars_and, Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, hpA | hpB, htp⟩
    · exact Or.inl ⟨p, hpA, htp⟩
    · exact Or.inr ⟨p, hpB, htp⟩
  · rintro (⟨p, hpA, htp⟩ | ⟨p, hpB, htp⟩)
    · exact ⟨p, Or.inl hpA, htp⟩
    · exact ⟨p, Or.inr hpB, htp⟩

/-- Subject-matter assignment distributes over disjunction as union. -/
@[simp, grind =]
theorem subjectMatter_or (s : P → Set T) (A B : PropFormula P) :
    subjectMatter s (PropFormula.or A B) = subjectMatter s A ∪ subjectMatter s B := by
  ext t
  simp only [subjectMatter_def, PropFormula.vars_or, Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, hpA | hpB, htp⟩
    · exact Or.inl ⟨p, hpA, htp⟩
    · exact Or.inr ⟨p, hpB, htp⟩
  · rintro (⟨p, hpA, htp⟩ | ⟨p, hpB, htp⟩)
    · exact ⟨p, Or.inl hpA, htp⟩
    · exact ⟨p, Or.inr hpB, htp⟩

/-- Subject-matter assignment distributes over implication as union. -/
@[simp, grind =]
theorem subjectMatter_imp (s : P → Set T) (A B : PropFormula P) :
    subjectMatter s (PropFormula.imp A B) = subjectMatter s A ∪ subjectMatter s B := by
  ext t
  simp only [subjectMatter_def, PropFormula.vars_imp, Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, hpA | hpB, htp⟩
    · exact Or.inl ⟨p, hpA, htp⟩
    · exact Or.inr ⟨p, hpB, htp⟩
  · rintro (⟨p, hpA, htp⟩ | ⟨p, hpB, htp⟩)
    · exact ⟨p, Or.inl hpA, htp⟩
    · exact ⟨p, Or.inr hpB, htp⟩

/-- Subject-matter assignment $s(\Gamma) = \bigcup_{A \in \Gamma} s(A)$ of a set of formulas. -/
def subjectMatterSet (s : P → Set T) (Γ : Set (PropFormula P)) : Set T :=
  ⋃ A ∈ Γ, subjectMatter s A

/-- Definitional expansion of `subjectMatterSet`. -/
theorem subjectMatterSet_def (s : P → Set T) (Γ : Set (PropFormula P)) :
    subjectMatterSet s Γ = ⋃ A ∈ Γ, subjectMatter s A := rfl

/-- When each variable is mapped to its singleton `{p}`, `subjectMatter` equals `A.vars`. -/
@[simp, grind =]
theorem subjectMatter_singleton (A : PropFormula P) :
    subjectMatter (fun p : P ↦ ({p} : Set P)) A = A.vars := by
  ext p
  simp only [subjectMatter_def, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    exists_eq_right']

/-- Classical dependence valuation $v_s$ relative to subject-matter assignment `s : P → Set T` and
implication mode `mode : DepMode`. -/
noncomputable def evalDep (mode : DepMode) (s : P → Set T) (v : P → Bool) : PropFormula P → Bool :=
  PropFormula.propRec
    (fun p ↦ v p)
    (fun _ ih ↦ !ih)
    (fun _ _ ihA ihB ↦ ihA && ihB)
    (fun _ _ ihA ihB ↦ ihA || ihB)
    (fun A B ihA ihB ↦
      by
        classical
        exact (!ihA || ihB) && decide (mode.rel (subjectMatter s A) (subjectMatter s B)))

/-- Evaluation of a propositional variable under `evalDep`. -/
@[simp, grind =]
theorem evalDep_var (mode : DepMode) (s : P → Set T) (v : P → Bool) (p : P) :
    evalDep mode s v (PropFormula.var p) = v p := rfl

/-- Evaluation of negation under `evalDep`. -/
@[simp, grind =]
theorem evalDep_neg (mode : DepMode) (s : P → Set T) (v : P → Bool) (A : PropFormula P) :
    evalDep mode s v (PropFormula.neg A) = !(evalDep mode s v A) := rfl

/-- Evaluation of conjunction under `evalDep`. -/
@[simp, grind =]
theorem evalDep_and (mode : DepMode) (s : P → Set T) (v : P → Bool) (A B : PropFormula P) :
    evalDep mode s v (PropFormula.and A B) = (evalDep mode s v A && evalDep mode s v B) := rfl

/-- Evaluation of disjunction under `evalDep`. -/
@[simp, grind =]
theorem evalDep_or (mode : DepMode) (s : P → Set T) (v : P → Bool) (A B : PropFormula P) :
    evalDep mode s v (PropFormula.or A B) = (evalDep mode s v A || evalDep mode s v B) := rfl

/-- Evaluation of implication under `evalDep`. -/
theorem evalDep_imp_eq_true_iff (mode : DepMode) (s : P → Set T) (v : P → Bool)
    (A B : PropFormula P) :
    evalDep mode s v (PropFormula.imp A B) = true ↔
      (evalDep mode s v A = false ∨ evalDep mode s v B = true) ∧
        mode.rel (subjectMatter s A) (subjectMatter s B) := by
  simp only [evalDep, PropFormula.propRec_imp, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]

/-- Variable-inclusion specialization of Epstein implication ($s(p) = \{p\}$, proscriptive
principle $\mathrm{var}(B) \subseteq \mathrm{var}(A)$). -/
theorem evalDep_singleton_subLeft_imp_iff (v : P → Bool) (A B : PropFormula P) :
    evalDep DepMode.subLeft (fun p : P ↦ ({p} : Set P)) v (PropFormula.imp A B) = true ↔
      (evalDep DepMode.subLeft (fun p : P ↦ ({p} : Set P)) v A = false ∨
        evalDep DepMode.subLeft (fun p : P ↦ ({p} : Set P)) v B = true) ∧
        B.vars ⊆ A.vars := by
  rw [evalDep_imp_eq_true_iff]
  simp only [DepMode.rel_def, subjectMatter_singleton]

/-- Converse variable-inclusion specialization of Epstein implication ($s(p) = \{p\}$,
$\mathrm{var}(A) \subseteq \mathrm{var}(B)$). -/
theorem evalDep_singleton_subRight_imp_iff (v : P → Bool) (A B : PropFormula P) :
    evalDep DepMode.subRight (fun p : P ↦ ({p} : Set P)) v (PropFormula.imp A B) = true ↔
      (evalDep DepMode.subRight (fun p : P ↦ ({p} : Set P)) v A = false ∨
        evalDep DepMode.subRight (fun p : P ↦ ({p} : Set P)) v B = true) ∧
        A.vars ⊆ B.vars := by
  rw [evalDep_imp_eq_true_iff]
  simp only [DepMode.rel_def, subjectMatter_singleton]

/-- A formula `A` is $s$-valid (for a fixed topic assignment `s` and mode `mode`) iff
`evalDep mode s v A = true` for every Boolean valuation `v : P → Bool`. -/
def IsDepValid (mode : DepMode) (s : P → Set T) (A : PropFormula P) : Prop :=
  ∀ v : P → Bool, evalDep mode s v A = true

/-- Definitional characterization of `IsDepValid`. -/
@[simp, grind =]
theorem isDepValid_iff (mode : DepMode) (s : P → Set T) (A : PropFormula P) :
    IsDepValid mode s A ↔ ∀ v : P → Bool, evalDep mode s v A = true := Iff.rfl

end DependenceSemantics

end Papers.arxiv_2610_08293
