module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen F. Siegel, Yuxin Zhou, "LAP: Simple
   Command-line Tools for Teaching Logic, Algorithms, and Proof in Computer Science",
   arXiv:2607.08000, https://arxiv.org/abs/2607.08000. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Algorithms.Lean.DPLL
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Logics.Propositional.Semantics
public import CslibFrontier.Logics.Propositional.TseitinCNF

/-!
# Propositional Logic Syntax, Normal Forms, and SAT Algorithms in LAP

This module formalizes the propositional logic syntax, semantics, normal-form conversions
(`nnf`, `cnf`, `dnf`, `tseytin`), and decision procedures (`dpll`, `sat`, `valid`, `equiv`)
described in Sections 1 and 2 of Siegel and Zhou, *LAP: Simple Command-line Tools for Teaching
Logic, Algorithms, and Proof in Computer Science* (`arXiv:2607.08000`, `main.tex:104-365`).

## Main definitions

* `Papers.arxiv_2607_08000.PLFormula`: LAP propositional formulas over an arbitrary atom type,
  with explicit constructors for `⊥`, `⊤`, `¬`, `∧`, `∨`, `→`, and `↔`.
* `Papers.arxiv_2607_08000.PLFormula.eval`, `evalSet`, `Satisfiable`, `Valid`, `Equiv`:
  Boolean truth-table semantics and finite-set model evaluation (`main.tex:329-330`).
* `Papers.arxiv_2607_08000.PLFormula.toProposition` and `ofProposition`: semantic bridges to
  `Cslib.Logic.PL.Proposition`.
* `Papers.arxiv_2607_08000.PLFormula.toNNF`, `toCNF`, `toDNF`, `tseytinCNF`,
  `tseytinNumberedCNF`: normal-form conversions onto `Cslib.Logic.PL.CNF` and `Cslib.Logic.PL.DNF`.
* `Papers.arxiv_2607_08000.PLFormula.satDPLL`, `validDPLL`, `equivDPLL`, `satBrute`: decision
  procedures built on `Cslib.Algorithms.Lean.DPLL.solve` and `Cslib.Logic.PL.bitsAssignment`.

## Main results

* `Papers.arxiv_2607_08000.PLFormula.isNNF_toNNF` and `eval_toNNF`: correctness of NNF conversion.
* `Papers.arxiv_2607_08000.PLFormula.eval_toCNF` and `eval_toDNF`: semantic equivalence of CNF
  and DNF conversions.
* `Papers.arxiv_2607_08000.PLFormula.satisfiable_tseytinCNF_iff` and
  `satisfiable_tseytinNumberedCNF_iff`: equisatisfiability and linear clause-count bounds for
  Tseytin's transformation.
* `Papers.arxiv_2607_08000.PLFormula.satDPLL_eq_true_iff`, `validDPLL_eq_true_iff`,
  `equivDPLL_eq_true_iff`, and `satBrute_eq_true_iff`: soundness and completeness of LAP's
  `tseytin | dpll`, `sat -alg brute`, `valid`, and `equiv` pipelines.
* Worked examples from `main.tex:209-210`, `320-321`, and `332-359`.
-/

public section

namespace Papers.arxiv_2607_08000

open Cslib.Logic.PL

universe u

/-- Propositional formulas in LAP (`main.tex:273-295`, Figure 8).
Unlike `Cslib.Logic.PL.Proposition`, negation (`neg`), verum (`verum`), and biconditional (`iff`)
are distinct syntactic constructors so that NNF conversion and natural deduction rules distinguish
`¬A` from `A → ⊥`. -/
inductive PLFormula (Atom : Type u) : Type u where
  /-- Atomic proposition. -/
  | atom (x : Atom)
  /-- Logical falsehood (`⊥`, `false`). -/
  | falsum
  /-- Logical truth (`⊤`, `true`). -/
  | verum
  /-- Logical negation (`¬`, `!`, `NOT`). -/
  | neg (φ : PLFormula Atom)
  /-- Conjunction (`∧`, `&`, `AND`). -/
  | and (φ ψ : PLFormula Atom)
  /-- Disjunction (`∨`, `|`, `OR`). -/
  | or (φ ψ : PLFormula Atom)
  /-- Implication (`→`, `->`, `IMPLIES`). -/
  | imp (φ ψ : PLFormula Atom)
  /-- Biconditional (`↔`, `<->`, `IFF`). -/
  | iff (φ ψ : PLFormula Atom)
  deriving DecidableEq

namespace PLFormula

variable {Atom : Type u}

/-- Boolean evaluation of a LAP propositional formula under a truth assignment. -/
def eval (v : Atom → Bool) : PLFormula Atom → Bool
  | atom x => v x
  | falsum => false
  | verum => true
  | neg φ => !(φ.eval v)
  | and φ ψ => φ.eval v && ψ.eval v
  | or φ ψ => φ.eval v || ψ.eval v
  | imp φ ψ => !(φ.eval v) || ψ.eval v
  | iff φ ψ => φ.eval v == ψ.eval v

@[simp] theorem eval_atom (v : Atom → Bool) (x : Atom) : (atom x).eval v = v x := by rfl
@[simp] theorem eval_falsum (v : Atom → Bool) : (falsum : PLFormula Atom).eval v = false := by rfl
@[simp] theorem eval_verum (v : Atom → Bool) : (verum : PLFormula Atom).eval v = true := by rfl
@[simp] theorem eval_neg (v : Atom → Bool) (φ : PLFormula Atom) :
    (neg φ).eval v = !(φ.eval v) := by rfl
@[simp] theorem eval_and (v : Atom → Bool) (φ ψ : PLFormula Atom) :
    (and φ ψ).eval v = (φ.eval v && ψ.eval v) := by rfl
@[simp] theorem eval_or (v : Atom → Bool) (φ ψ : PLFormula Atom) :
    (or φ ψ).eval v = (φ.eval v || ψ.eval v) := by rfl
@[simp] theorem eval_imp (v : Atom → Bool) (φ ψ : PLFormula Atom) :
    (imp φ ψ).eval v = (!(φ.eval v) || ψ.eval v) := by rfl
@[simp] theorem eval_iff (v : Atom → Bool) (φ ψ : PLFormula Atom) :
    (iff φ ψ).eval v = (φ.eval v == ψ.eval v) := by rfl

/-- Evaluate a formula at a finite-support model represented by the set of propositions assigned
`true` (`main.tex:329-330`, `RestrictedModel.java`). -/
def evalSet [DecidableEq Atom] (M : Finset Atom) (φ : PLFormula Atom) : Bool :=
  φ.eval (fun x ↦ decide (x ∈ M))

/-- A propositional formula is satisfiable if some truth assignment makes it `true`. -/
def Satisfiable (φ : PLFormula Atom) : Prop :=
  ∃ v : Atom → Bool, φ.eval v = true

/-- A propositional formula is valid (a tautology) if every truth assignment makes it `true`. -/
def Valid (φ : PLFormula Atom) : Prop :=
  ∀ v : Atom → Bool, φ.eval v = true

/-- Two propositional formulas are semantically equivalent if they have identical truth values
under every assignment. -/
def Equiv (φ ψ : PLFormula Atom) : Prop :=
  ∀ v : Atom → Bool, φ.eval v = ψ.eval v

/-- Characterization of `Satisfiable`. -/
theorem satisfiable_iff (φ : PLFormula Atom) :
    φ.Satisfiable ↔ ∃ v : Atom → Bool, φ.eval v = true := by
  rfl

/-- Characterization of `Valid`. -/
theorem valid_iff (φ : PLFormula Atom) :
    φ.Valid ↔ ∀ v : Atom → Bool, φ.eval v = true := by
  rfl

/-- Characterization of `Equiv`. -/
theorem equiv_iff (φ ψ : PLFormula Atom) :
    φ.Equiv ψ ↔ ∀ v : Atom → Bool, φ.eval v = ψ.eval v := by
  rfl

/-- A formula is valid if and only if its negation is unsatisfiable. -/
theorem valid_iff_not_satisfiable_neg (φ : PLFormula Atom) :
    φ.Valid ↔ ¬ (neg φ).Satisfiable := by
  constructor
  · intro h ⟨v, hv⟩
    have hv' := h v
    simp [hv'] at hv
  · intro h v
    cases hval : φ.eval v with
    | true => rfl
    | false =>
      exfalso
      exact h ⟨v, by simp [hval]⟩

/-- Two formulas are semantically equivalent if and only if their biconditional is valid. -/
theorem equiv_iff_valid_iff (φ ψ : PLFormula Atom) :
    φ.Equiv ψ ↔ (iff φ ψ).Valid := by
  constructor
  · intro h v
    simp [h v]
  · intro h v
    have hv := h v
    simpa [eval_iff] using hv

/-- Number of AST nodes in a LAP propositional formula. -/
def size : PLFormula Atom → ℕ
  | atom _ | falsum | verum => 1
  | neg φ => φ.size + 1
  | and φ ψ | or φ ψ | imp φ ψ | iff φ ψ => φ.size + ψ.size + 1

/-- Every formula has strictly positive size. -/
theorem size_pos (φ : PLFormula Atom) : 0 < φ.size := by
  cases φ <;> simp [size]

/-- List of atomic propositions occurring in a formula. -/
def atoms : PLFormula Atom → List Atom
  | atom x => [x]
  | falsum | verum => []
  | neg φ => φ.atoms
  | and φ ψ | or φ ψ | imp φ ψ | iff φ ψ => φ.atoms ++ ψ.atoms

@[simp] theorem atoms_atom (x : Atom) : (atom x).atoms = [x] := by rfl
@[simp] theorem atoms_falsum : (falsum : PLFormula Atom).atoms = [] := by rfl
@[simp] theorem atoms_verum : (verum : PLFormula Atom).atoms = [] := by rfl
@[simp] theorem atoms_neg (φ : PLFormula Atom) : (neg φ).atoms = φ.atoms := by rfl
@[simp] theorem atoms_and (φ ψ : PLFormula Atom) :
    (and φ ψ).atoms = φ.atoms ++ ψ.atoms := by rfl
@[simp] theorem atoms_or (φ ψ : PLFormula Atom) :
    (or φ ψ).atoms = φ.atoms ++ ψ.atoms := by rfl
@[simp] theorem atoms_imp (φ ψ : PLFormula Atom) :
    (imp φ ψ).atoms = φ.atoms ++ ψ.atoms := by rfl
@[simp] theorem atoms_iff (φ ψ : PLFormula Atom) :
    (iff φ ψ).atoms = φ.atoms ++ ψ.atoms := by rfl

/-- Two assignments agreeing on all atoms of `φ` assign `φ` the same truth value. -/
theorem eval_congr {v w : Atom → Bool} {φ : PLFormula Atom}
    (h : ∀ x ∈ φ.atoms, v x = w x) : φ.eval v = φ.eval w := by
  induction φ with
  | atom x => exact h x (by simp [atoms])
  | falsum | verum => rfl
  | neg φ ih => simp [ih h]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ | iff φ ψ ih₁ ih₂ =>
    have h₁ : ∀ x ∈ φ.atoms, v x = w x := fun x hx ↦ h x (by simp [atoms, hx])
    have h₂ : ∀ x ∈ ψ.atoms, v x = w x := fun x hx ↦ h x (by simp [atoms, hx])
    simp [ih₁ h₁, ih₂ h₂]

/-! ### Bridge to `Cslib.Logic.PL.Proposition` -/

/-- Translate a LAP propositional formula into `Cslib.Logic.PL.Proposition`. -/
def toProposition : PLFormula Atom → Proposition Atom
  | atom x => .atom x
  | falsum => .falsum
  | verum => Proposition.verum
  | neg φ => Proposition.neg φ.toProposition
  | and φ ψ => .and φ.toProposition ψ.toProposition
  | or φ ψ => .or φ.toProposition ψ.toProposition
  | imp φ ψ => .imp φ.toProposition ψ.toProposition
  | iff φ ψ =>
      .and (.imp φ.toProposition ψ.toProposition) (.imp ψ.toProposition φ.toProposition)

@[simp] theorem toProposition_atom (x : Atom) : (atom x).toProposition = .atom x := by rfl
@[simp] theorem toProposition_falsum : (falsum : PLFormula Atom).toProposition = .falsum := by rfl
@[simp] theorem toProposition_verum :
    (verum : PLFormula Atom).toProposition = Proposition.verum := by rfl
@[simp] theorem toProposition_neg (φ : PLFormula Atom) :
    (neg φ).toProposition = Proposition.neg φ.toProposition := by rfl
@[simp] theorem toProposition_and (φ ψ : PLFormula Atom) :
    (and φ ψ).toProposition = .and φ.toProposition ψ.toProposition := by rfl
@[simp] theorem toProposition_or (φ ψ : PLFormula Atom) :
    (or φ ψ).toProposition = .or φ.toProposition ψ.toProposition := by rfl
@[simp] theorem toProposition_imp (φ ψ : PLFormula Atom) :
    (imp φ ψ).toProposition = .imp φ.toProposition ψ.toProposition := by rfl
@[simp] theorem toProposition_iff (φ ψ : PLFormula Atom) :
    (iff φ ψ).toProposition =
      .and (.imp φ.toProposition ψ.toProposition) (.imp ψ.toProposition φ.toProposition) := by rfl

/-- Embed a `Cslib.Logic.PL.Proposition` into LAP propositional formulas. -/
def ofProposition : Proposition Atom → PLFormula Atom
  | .atom x => atom x
  | .falsum => falsum
  | .and A B => and (ofProposition A) (ofProposition B)
  | .or A B => or (ofProposition A) (ofProposition B)
  | .imp A B => imp (ofProposition A) (ofProposition B)

@[simp] theorem ofProposition_atom (x : Atom) : ofProposition (.atom x) = atom x := by rfl
@[simp] theorem ofProposition_falsum :
    ofProposition (.falsum : Proposition Atom) = falsum := by rfl
@[simp] theorem ofProposition_and (A B : Proposition Atom) :
    ofProposition (.and A B) = and (ofProposition A) (ofProposition B) := by rfl
@[simp] theorem ofProposition_or (A B : Proposition Atom) :
    ofProposition (.or A B) = or (ofProposition A) (ofProposition B) := by rfl
@[simp] theorem ofProposition_imp (A B : Proposition Atom) :
    ofProposition (.imp A B) = imp (ofProposition A) (ofProposition B) := by rfl

/-- Round-trip identity: translating `ofProposition A` back gives `A`. -/
@[simp] theorem toProposition_ofProposition (A : Proposition Atom) :
    (ofProposition A).toProposition = A := by
  induction A with
  | atom _ | falsum => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Translation to `Cslib.Logic.PL.Proposition` preserves Boolean evaluation. -/
theorem eval_toProposition (v : Atom → Bool) (φ : PLFormula Atom) :
    φ.toProposition.eval v = φ.eval v := by
  induction φ with
  | atom x => rfl
  | falsum => rfl
  | verum => rfl
  | neg φ ih =>
    simp only [toProposition_neg, Proposition.eval_imp_bool,
      Proposition.eval_bot_bool, Bool.or_false, ih, eval_neg]
  | and φ ψ ih₁ ih₂ =>
    simp only [toProposition, Proposition.eval_and_bool, ih₁, ih₂, eval_and]
  | or φ ψ ih₁ ih₂ =>
    simp only [toProposition, Proposition.eval_or_bool, ih₁, ih₂, eval_or]
  | imp φ ψ ih₁ ih₂ =>
    simp only [toProposition, Proposition.eval_imp_bool, ih₁, ih₂, eval_imp]
  | iff φ ψ ih₁ ih₂ =>
    simp only [toProposition, Proposition.eval_and_bool, Proposition.eval_imp_bool,
      ih₁, ih₂, eval_iff]
    cases φ.eval v <;> cases ψ.eval v <;> rfl

/-- Embedding from `Cslib.Logic.PL.Proposition` preserves Boolean evaluation. -/
theorem eval_ofProposition (v : Atom → Bool) (A : Proposition Atom) :
    (ofProposition A).eval v = A.eval v := by
  induction A with
  | atom x => rfl
  | falsum => rfl
  | and A B ih₁ ih₂ => simp [ofProposition, ih₁, ih₂]
  | or A B ih₁ ih₂ => simp [ofProposition, ih₁, ih₂]
  | imp A B ih₁ ih₂ => simp [ofProposition, ih₁, ih₂]

/-! ### Negation Normal Form (`lap nnf`, Figure 1 & Section 2.3) -/

/-- A LAP propositional formula is in negation normal form (NNF) when negation applies only to
atomic propositions and the only binary connectives are conjunction and disjunction. -/
inductive IsNNF : PLFormula Atom → Prop where
  /-- Every atomic proposition is in NNF. -/
  | atom (x : Atom) : IsNNF (atom x)
  /-- Every negated atomic proposition is in NNF. -/
  | negAtom (x : Atom) : IsNNF (neg (atom x))
  /-- `⊥` is in NNF. -/
  | falsum : IsNNF falsum
  /-- `⊤` is in NNF. -/
  | verum : IsNNF verum
  /-- Conjunction of NNF formulas is in NNF. -/
  | and {φ ψ : PLFormula Atom} : IsNNF φ → IsNNF ψ → IsNNF (and φ ψ)
  /-- Disjunction of NNF formulas is in NNF. -/
  | or {φ ψ : PLFormula Atom} : IsNNF φ → IsNNF ψ → IsNNF (or φ ψ)

/-- Executable recognizer for negation normal form. -/
def isNNF : PLFormula Atom → Bool
  | atom _ | falsum | verum | neg (atom _) => true
  | and φ ψ | or φ ψ => φ.isNNF && ψ.isNNF
  | _ => false

/-- Soundness and completeness of the computable NNF recognizer. -/
theorem isNNF_eq_true_iff (φ : PLFormula Atom) : φ.isNNF = true ↔ φ.IsNNF := by
  induction φ with
  | atom x => exact ⟨fun _ ↦ .atom x, fun _ ↦ rfl⟩
  | falsum => exact ⟨fun _ ↦ .falsum, fun _ ↦ rfl⟩
  | verum => exact ⟨fun _ ↦ .verum, fun _ ↦ rfl⟩
  | neg ψ _ =>
    cases ψ with
    | atom x => exact ⟨fun _ ↦ .negAtom x, fun _ ↦ rfl⟩
    | falsum | verum | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ =>
      exact ⟨by simp [isNNF], fun h ↦ by cases h⟩
  | and φ ψ ih₁ ih₂ =>
    constructor
    · intro h
      simp only [isNNF, Bool.and_eq_true] at h
      exact .and (ih₁.1 h.1) (ih₂.1 h.2)
    · intro h
      cases h with
      | and h₁ h₂ => simp [isNNF, ih₁.2 h₁, ih₂.2 h₂]
  | or φ ψ ih₁ ih₂ =>
    constructor
    · intro h
      simp only [isNNF, Bool.and_eq_true] at h
      exact .or (ih₁.1 h.1) (ih₂.1 h.2)
    · intro h
      cases h with
      | or h₁ h₂ => simp [isNNF, ih₁.2 h₁, ih₂.2 h₂]
  | imp _ _ _ _ | iff _ _ _ _ =>
    exact ⟨by simp [isNNF], fun h ↦ by cases h⟩

/-- Polarity-directed conversion to negation normal form (`pol = true` converts `φ`,
`pol = false` converts `¬φ`). -/
def toNNFAux : Bool → PLFormula Atom → PLFormula Atom
  | true, atom x => atom x
  | false, atom x => neg (atom x)
  | true, falsum => falsum
  | false, falsum => verum
  | true, verum => verum
  | false, verum => falsum
  | pol, neg φ => toNNFAux (!pol) φ
  | true, and φ ψ => and (toNNFAux true φ) (toNNFAux true ψ)
  | false, and φ ψ => or (toNNFAux false φ) (toNNFAux false ψ)
  | true, or φ ψ => or (toNNFAux true φ) (toNNFAux true ψ)
  | false, or φ ψ => and (toNNFAux false φ) (toNNFAux false ψ)
  | true, imp φ ψ => or (toNNFAux false φ) (toNNFAux true ψ)
  | false, imp φ ψ => and (toNNFAux true φ) (toNNFAux false ψ)
  | true, iff φ ψ =>
      and (or (toNNFAux false φ) (toNNFAux true ψ))
        (or (toNNFAux false ψ) (toNNFAux true φ))
  | false, iff φ ψ =>
      or (and (toNNFAux true φ) (toNNFAux false ψ))
        (and (toNNFAux false φ) (toNNFAux true ψ))

/-- Convert a LAP propositional formula to an equivalent formula in negation normal form
(`lap nnf`, `main.tex:153, 246, 299`). -/
def toNNF (φ : PLFormula Atom) : PLFormula Atom :=
  toNNFAux true φ

private theorem isNNF_toNNFAux (pol : Bool) (φ : PLFormula Atom) :
    (toNNFAux pol φ).IsNNF := by
  induction φ generalizing pol with
  | atom x => cases pol <;> constructor
  | falsum => cases pol <;> constructor
  | verum => cases pol <;> constructor
  | neg φ ih => simpa [toNNFAux] using ih (!pol)
  | and φ ψ ih₁ ih₂ =>
    cases pol
    · exact .or (ih₁ false) (ih₂ false)
    · exact .and (ih₁ true) (ih₂ true)
  | or φ ψ ih₁ ih₂ =>
    cases pol
    · exact .and (ih₁ false) (ih₂ false)
    · exact .or (ih₁ true) (ih₂ true)
  | imp φ ψ ih₁ ih₂ =>
    cases pol
    · exact .and (ih₁ true) (ih₂ false)
    · exact .or (ih₁ false) (ih₂ true)
  | iff φ ψ ih₁ ih₂ =>
    cases pol
    · exact .or (.and (ih₁ true) (ih₂ false)) (.and (ih₁ false) (ih₂ true))
    · exact .and (.or (ih₁ false) (ih₂ true)) (.or (ih₂ false) (ih₁ true))

private theorem eval_toNNFAux (v : Atom → Bool) (pol : Bool) (φ : PLFormula Atom) :
    (toNNFAux pol φ).eval v = (if pol then φ.eval v else !(φ.eval v)) := by
  induction φ generalizing pol with
  | atom x => cases pol <;> rfl
  | falsum => cases pol <;> rfl
  | verum => cases pol <;> rfl
  | neg φ ih =>
    simp only [toNNFAux, ih (!pol), eval_neg]
    cases pol <;> simp
  | and φ ψ ih₁ ih₂ =>
    cases pol <;> simp [toNNFAux, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    cases pol <;> simp [toNNFAux, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    cases pol <;> simp [toNNFAux, ih₁, ih₂]
  | iff φ ψ ih₁ ih₂ =>
    cases pol <;> simp only [toNNFAux, eval_and, eval_or, eval_iff, ih₁, ih₂,
      Bool.false_eq_true, ↓reduceIte] <;> cases φ.eval v <;> cases ψ.eval v <;> rfl

/-- The output of `toNNF` is always in negation normal form. -/
theorem isNNF_toNNF (φ : PLFormula Atom) : φ.toNNF.IsNNF := by
  exact isNNF_toNNFAux true φ

/-- `toNNF` preserves truth values under every valuation. -/
theorem eval_toNNF (v : Atom → Bool) (φ : PLFormula Atom) :
    φ.toNNF.eval v = φ.eval v := by
  exact eval_toNNFAux v true φ

/-- `toNNF` produces a semantically equivalent formula. -/
theorem equiv_toNNF (φ : PLFormula Atom) : φ.toNNF.Equiv φ := by
  intro v
  exact eval_toNNF v φ

/-! ### Conjunctive and Disjunctive Normal Forms (`lap cnf` / `lap dnf`, Section 2.3) -/

/-- Distributive disjunction of two CNF formulas: `(⋀ Cᵢ) ∨ (⋀ Dⱼ) ≡ ⋀ᵢ,ⱼ (Cᵢ ∨ Dⱼ)`. -/
def cnfOr (φ ψ : CNF Atom) : CNF Atom :=
  φ.flatMap fun c₁ ↦ ψ.map fun c₂ ↦ c₁ ++ c₂

/-- Semantics of distributive CNF disjunction. -/
theorem eval_cnfOr (v : Atom → Bool) (φ ψ : CNF Atom) :
    (cnfOr φ ψ).eval v = (φ.eval v || ψ.eval v) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff,
    CNF.eval_eq_true_iff]
  simp only [cnfOr, List.mem_flatMap, List.mem_map]
  constructor
  · intro h
    by_cases hφ : ∀ c ∈ φ, c.eval v = true
    · exact Or.inl hφ
    · right
      push Not at hφ
      obtain ⟨c₁, hc₁, hne⟩ := hφ
      intro c₂ hc₂
      have h12 := h (c₁ ++ c₂) ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      rw [Clause.eval_eq_true_iff] at h12 ⊢
      obtain ⟨l, hl, hval⟩ := h12
      rcases List.mem_append.1 hl with hl₁ | hl₂
      · exfalso
        exact hne ((Clause.eval_eq_true_iff v c₁).2 ⟨l, hl₁, hval⟩)
      · exact ⟨l, hl₂, hval⟩
  · rintro (hφ | hψ) c ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    · rw [Clause.eval_eq_true_iff]
      obtain ⟨l, hl, hval⟩ := (Clause.eval_eq_true_iff v c₁).1 (hφ c₁ hc₁)
      exact ⟨l, List.mem_append_left c₂ hl, hval⟩
    · rw [Clause.eval_eq_true_iff]
      obtain ⟨l, hl, hval⟩ := (Clause.eval_eq_true_iff v c₂).1 (hψ c₂ hc₂)
      exact ⟨l, List.mem_append_right c₁ hl, hval⟩

/-- Polarity-directed conversion of a LAP formula into `Cslib.Logic.PL.CNF`. -/
def toCNFAux : Bool → PLFormula Atom → CNF Atom
  | true, atom x => [[(x, true)]]
  | false, atom x => [[(x, false)]]
  | true, falsum => [[]]
  | false, falsum => []
  | true, verum => []
  | false, verum => [[]]
  | pol, neg φ => toCNFAux (!pol) φ
  | true, and φ ψ => toCNFAux true φ ++ toCNFAux true ψ
  | false, and φ ψ => cnfOr (toCNFAux false φ) (toCNFAux false ψ)
  | true, or φ ψ => cnfOr (toCNFAux true φ) (toCNFAux true ψ)
  | false, or φ ψ => toCNFAux false φ ++ toCNFAux false ψ
  | true, imp φ ψ => cnfOr (toCNFAux false φ) (toCNFAux true ψ)
  | false, imp φ ψ => toCNFAux true φ ++ toCNFAux false ψ
  | true, iff φ ψ =>
      cnfOr (toCNFAux false φ) (toCNFAux true ψ) ++
        cnfOr (toCNFAux false ψ) (toCNFAux true φ)
  | false, iff φ ψ =>
      cnfOr (toCNFAux true φ ++ toCNFAux false ψ)
        (toCNFAux false φ ++ toCNFAux true ψ)

/-- Convert a LAP propositional formula to an equivalent `Cslib.Logic.PL.CNF` formula
(`lap cnf`, `main.tex:247, 299-323`). -/
def toCNF (φ : PLFormula Atom) : CNF Atom :=
  toCNFAux true φ

private theorem eval_toCNFAux (v : Atom → Bool) (pol : Bool) (φ : PLFormula Atom) :
    (toCNFAux pol φ).eval v = (if pol then φ.eval v else !(φ.eval v)) := by
  induction φ generalizing pol with
  | atom x =>
    cases pol <;> simp [toCNFAux, CNF.eval_cons, Clause.eval_cons, Literal.eval_mk]
  | falsum =>
    cases pol <;> simp [toCNFAux]
  | verum =>
    cases pol <;> simp [toCNFAux]
  | neg φ ih =>
    simp only [toCNFAux, ih (!pol), eval_neg]
    cases pol <;> simp
  | and φ ψ ih₁ ih₂ =>
    cases pol <;> simp [toCNFAux, eval_cnfOr, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    cases pol <;> simp [toCNFAux, eval_cnfOr, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    cases pol <;> simp [toCNFAux, eval_cnfOr, ih₁, ih₂]
  | iff φ ψ ih₁ ih₂ =>
    cases pol <;> simp only [toCNFAux, CNF.eval_append, eval_cnfOr, eval_iff, ih₁, ih₂,
      Bool.false_eq_true, ↓reduceIte] <;> cases φ.eval v <;> cases ψ.eval v <;> rfl

/-- `toCNF` preserves Boolean truth values under every valuation. -/
theorem eval_toCNF (v : Atom → Bool) (φ : PLFormula Atom) :
    φ.toCNF.eval v = φ.eval v := by
  exact eval_toCNFAux v true φ

/-- `toCNF` preserves satisfiability. -/
theorem satisfiable_toCNF_iff (φ : PLFormula Atom) :
    φ.toCNF.Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, (eval_toCNF v φ).symm.trans hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, (eval_toCNF v φ).trans hv⟩

/-- Convert a LAP propositional formula to an equivalent `Cslib.Logic.PL.DNF` formula via De Morgan
duality (`Cslib.Logic.PL.CNF.negate`; `lap dnf`, `main.tex:248, 299`). -/
def toDNF (φ : PLFormula Atom) : DNF Atom :=
  (neg φ).toCNF.negate

/-- `toDNF` preserves Boolean truth values under every valuation. -/
theorem eval_toDNF (v : Atom → Bool) (φ : PLFormula Atom) :
    φ.toDNF.eval v = φ.eval v := by
  simp [toDNF, eval_toCNF]

/-! ### Tseytin Transformation and DPLL Pipeline (`lap tseytin | lap dpll`, Sections 1–2) -/

/-- The symbolic Tseytin transformation of a LAP formula, delegating directly to
`Cslib.Logic.PL.Proposition.tseitinCNF`. -/
def tseytinCNF (φ : PLFormula Atom) : CNF (Atom ⊕ Proposition Atom) :=
  φ.toProposition.tseitinCNF

/-- Equisatisfiability of `tseytinCNF`, directly via
`Cslib.Logic.PL.Proposition.satisfiable_tseitinCNF_iff`. -/
theorem satisfiable_tseytinCNF_iff (φ : PLFormula Atom) :
    φ.tseytinCNF.Satisfiable ↔ φ.Satisfiable := by
  rw [tseytinCNF, Proposition.satisfiable_tseitinCNF_iff, Satisfiable]
  exact exists_congr fun v ↦ by rw [eval_toProposition]

/-- Linear clause-count bound for `tseytinCNF`, via
`Cslib.Logic.PL.Proposition.length_tseitinCNF_le`. -/
theorem length_tseitinCNF_le (φ : PLFormula Atom) :
    φ.tseytinCNF.length ≤ 3 * φ.toProposition.size + 1 := by
  exact Proposition.length_tseitinCNF_le φ.toProposition

/-- Every clause of `tseytinCNF` has at most three literals, via
`Cslib.Logic.PL.Proposition.length_le_three_of_mem_tseitinCNF`. -/
theorem length_le_three_of_mem_tseitinCNF {φ : PLFormula Atom}
    {c : Clause (Atom ⊕ Proposition Atom)} (hc : c ∈ φ.tseytinCNF) :
    c.length ≤ 3 := by
  exact Proposition.length_le_three_of_mem_tseitinCNF hc

/-- Intermediate state of the numbered Tseytin traversal over `Fin n` atoms producing a `CNF ℕ`
directly consumable by `Cslib.Algorithms.Lean.DPLL.solve`. -/
@[ext] structure TseytinState where
  /-- Numeric variable assigned to the current subformula. -/
  var : ℕ
  /-- Next fresh numeric variable index not yet allocated. -/
  next : ℕ
  /-- Accumulated definitional clauses in `CNF ℕ`. -/
  clauses : CNF ℕ

/-- Post-order Tseytin clause generator allocating fresh variable numbers starting from `k` for
non-atomic subformulas of a formula over `Fin n`. -/
def tseytinClauses {n : ℕ} : PLFormula (Fin n) → ℕ → CNF ℕ → TseytinState
  | atom i, k, acc => ⟨i.val, k, acc⟩
  | falsum, k, acc => ⟨k, k + 1, [(k, false)] :: acc⟩
  | verum, k, acc => ⟨k, k + 1, [(k, true)] :: acc⟩
  | neg φ, k, acc =>
    let a := tseytinClauses φ k acc
    let x := a.next
    ⟨x, x + 1,
      [[(x, false), (a.var, false)],
        [(x, true), (a.var, true)]] ++ a.clauses⟩
  | and φ ψ, k, acc =>
    let a := tseytinClauses φ k acc
    let b := tseytinClauses ψ a.next a.clauses
    let x := b.next
    ⟨x, x + 1,
      [[(x, false), (a.var, true)],
        [(x, false), (b.var, true)],
        [(x, true), (a.var, false), (b.var, false)]] ++ b.clauses⟩
  | or φ ψ, k, acc =>
    let a := tseytinClauses φ k acc
    let b := tseytinClauses ψ a.next a.clauses
    let x := b.next
    ⟨x, x + 1,
      [[(x, true), (a.var, false)],
        [(x, true), (b.var, false)],
        [(x, false), (a.var, true), (b.var, true)]] ++ b.clauses⟩
  | imp φ ψ, k, acc =>
    let a := tseytinClauses φ k acc
    let b := tseytinClauses ψ a.next a.clauses
    let x := b.next
    ⟨x, x + 1,
      [[(x, true), (a.var, true)],
        [(x, true), (b.var, false)],
        [(x, false), (a.var, false), (b.var, true)]] ++ b.clauses⟩
  | iff φ ψ, k, acc =>
    let a := tseytinClauses φ k acc
    let b := tseytinClauses ψ a.next a.clauses
    let x := b.next
    ⟨x, x + 1,
      [[(x, false), (a.var, false), (b.var, true)],
        [(x, false), (a.var, true), (b.var, false)],
        [(x, true), (a.var, false), (b.var, false)],
        [(x, true), (a.var, true), (b.var, true)]] ++ b.clauses⟩

/-- Numbered Tseytin transformation producing a `CNF ℕ` ready for `Cslib.Algorithms.Lean.DPLL`. -/
def tseytinNumberedCNF {n : ℕ} (φ : PLFormula (Fin n)) : CNF ℕ :=
  let r := tseytinClauses φ n []
  [(r.var, true)] :: r.clauses

private theorem tseytinClauses_bounds {n : ℕ} (φ : PLFormula (Fin n)) (k : ℕ) (acc : CNF ℕ)
    (hn : n ≤ k) (hacc : ∀ w ∈ acc.vars, w < k) :
    k ≤ (tseytinClauses φ k acc).next ∧
      (tseytinClauses φ k acc).var < (tseytinClauses φ k acc).next ∧
      (∀ w ∈ (tseytinClauses φ k acc).clauses.vars, w < (tseytinClauses φ k acc).next) := by
  induction φ generalizing k acc with
  | atom i =>
    refine ⟨le_rfl, Nat.lt_of_lt_of_le i.isLt hn, hacc⟩
  | falsum | verum =>
    simp only [tseytinClauses]
    refine ⟨Nat.le_succ k, Nat.lt_succ_self k, fun w hw ↦ ?_⟩
    rw [CNF.mem_vars] at hw
    obtain ⟨c, hc, b, hb⟩ := hw
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      omega
    · exact Nat.lt_trans (hacc w (CNF.mem_vars.2 ⟨c, hc, b, hb⟩)) (Nat.lt_succ_self k)
  | neg φ ih =>
    simp only [tseytinClauses]
    obtain ⟨hka, hva, hca⟩ := ih k acc hn hacc
    refine ⟨by omega, Nat.lt_succ_self _, fun w hw ↦ ?_⟩
    rw [CNF.mem_vars] at hw
    obtain ⟨c, hc, b, hb⟩ := hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl) | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      omega
    · exact Nat.lt_trans (hca w (CNF.mem_vars.2 ⟨c, hc, b, hb⟩)) (Nat.lt_succ_self _)
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    simp only [tseytinClauses]
    obtain ⟨hka, hva, hca⟩ := ih₁ k acc hn hacc
    obtain ⟨hab, hvb, hcb⟩ := ih₂ _ _ (Nat.le_trans hn hka) hca
    refine ⟨by omega, Nat.lt_succ_self _, fun w hw ↦ ?_⟩
    rw [CNF.mem_vars] at hw
    obtain ⟨c, hc, b, hb⟩ := hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl) | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      omega
    · exact Nat.lt_trans (hcb w (CNF.mem_vars.2 ⟨c, hc, b, hb⟩)) (Nat.lt_succ_self _)
  | iff φ ψ ih₁ ih₂ =>
    simp only [tseytinClauses]
    obtain ⟨hka, hva, hca⟩ := ih₁ k acc hn hacc
    obtain ⟨hab, hvb, hcb⟩ := ih₂ _ _ (Nat.le_trans hn hka) hca
    refine ⟨by omega, Nat.lt_succ_self _, fun w hw ↦ ?_⟩
    rw [CNF.mem_vars] at hw
    obtain ⟨c, hc, b, hb⟩ := hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl | rfl) | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      omega
    · exact Nat.lt_trans (hcb w (CNF.mem_vars.2 ⟨c, hc, b, hb⟩)) (Nat.lt_succ_self _)

private theorem eval_tseytinClauses_sound {n : ℕ} {σ : ℕ → Bool}
    (φ : PLFormula (Fin n)) (k : ℕ) (acc : CNF ℕ)
    (h : (tseytinClauses φ k acc).clauses.eval σ = true) :
    acc.eval σ = true ∧
      σ (tseytinClauses φ k acc).var = φ.eval (fun i : Fin n ↦ σ i.val) := by
  induction φ generalizing k acc with
  | atom i => exact ⟨h, rfl⟩
  | falsum =>
    simp only [tseytinClauses, CNF.eval_cons, Clause.eval_cons, Literal.eval_mk,
      Clause.eval_nil, Bool.or_false, beq_iff_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.2, h.1⟩
  | verum =>
    simp only [tseytinClauses, CNF.eval_cons, Clause.eval_cons, Literal.eval_mk,
      Clause.eval_nil, Bool.or_false, beq_iff_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.2, h.1⟩
  | neg φ ih =>
    simp only [tseytinClauses, CNF.eval_append, Bool.and_eq_true] at h ⊢
    obtain ⟨hgate, ha⟩ := h
    obtain ⟨hacc, hA⟩ := ih k acc ha
    refine ⟨hacc, ?_⟩
    simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true] at hgate
    rw [eval_neg, ← hA]
    revert hgate
    cases σ (tseytinClauses φ k acc).next <;> cases σ (tseytinClauses φ k acc).var <;> decide
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ | iff φ ψ ih₁ ih₂ =>
    simp only [tseytinClauses, CNF.eval_append, Bool.and_eq_true] at h ⊢
    obtain ⟨hgate, hb⟩ := h
    obtain ⟨ha, hB⟩ := ih₂ _ _ hb
    obtain ⟨hacc, hA⟩ := ih₁ k acc ha
    refine ⟨hacc, ?_⟩
    simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true] at hgate
    simp only [eval_and, eval_or, eval_imp, eval_iff, ← hA, ← hB]
    revert hgate
    cases σ (tseytinClauses ψ (tseytinClauses φ k acc).next
        (tseytinClauses φ k acc).clauses).next <;>
      cases σ (tseytinClauses φ k acc).var <;>
      cases σ (tseytinClauses ψ (tseytinClauses φ k acc).next
        (tseytinClauses φ k acc).clauses).var <;>
      decide

private theorem eval_tseytinClauses_complete {n : ℕ} (v : Fin n → Bool)
    (φ : PLFormula (Fin n)) (k : ℕ) (acc : CNF ℕ) (σ₀ : ℕ → Bool)
    (hn : n ≤ k) (hv : ∀ i : Fin n, σ₀ i.val = v i)
    (hacc_vars : ∀ w ∈ acc.vars, w < k) (hacc_eval : acc.eval σ₀ = true) :
    ∃ σ : ℕ → Bool,
      (∀ w < k, σ w = σ₀ w) ∧
      (tseytinClauses φ k acc).clauses.eval σ = true ∧
      σ (tseytinClauses φ k acc).var = φ.eval v := by
  induction φ generalizing k acc σ₀ with
  | atom i =>
    exact ⟨σ₀, fun _ _ ↦ rfl, hacc_eval, hv i⟩
  | falsum =>
    let σ : ℕ → Bool := Function.update σ₀ k false
    have hacc' : acc.eval σ = true := by
      rw [CNF.eval_congr (fun w hw ↦ Function.update_of_ne (Nat.ne_of_lt (hacc_vars w hw)) _ _)]
      exact hacc_eval
    refine ⟨σ, fun w hw ↦ Function.update_of_ne (Nat.ne_of_lt hw) _ _, ?_, ?_⟩
    · simp only [tseytinClauses, CNF.eval_cons, Clause.eval_cons, Literal.eval_mk,
        Clause.eval_nil, Bool.or_false, hacc', Bool.and_true]
      simp [σ]
    · simp [tseytinClauses, σ]
  | verum =>
    let σ : ℕ → Bool := Function.update σ₀ k true
    have hacc' : acc.eval σ = true := by
      rw [CNF.eval_congr (fun w hw ↦ Function.update_of_ne (Nat.ne_of_lt (hacc_vars w hw)) _ _)]
      exact hacc_eval
    refine ⟨σ, fun w hw ↦ Function.update_of_ne (Nat.ne_of_lt hw) _ _, ?_, ?_⟩
    · simp only [tseytinClauses, CNF.eval_cons, Clause.eval_cons, Literal.eval_mk,
        Clause.eval_nil, Bool.or_false, hacc', Bool.and_true]
      simp [σ]
    · simp [tseytinClauses, σ]
  | neg φ ih =>
    obtain ⟨σ₁, hσ₁_eq, hσ₁_eval, hσ₁_var⟩ := ih k acc σ₀ hn hv hacc_vars hacc_eval
    obtain ⟨hka, hva, hca⟩ := tseytinClauses_bounds φ k acc hn hacc_vars
    let a := tseytinClauses φ k acc
    let σ : ℕ → Bool := Function.update σ₁ a.next (!(φ.eval v))
    have hσ_lt : ∀ w < a.next, σ w = σ₁ w := fun w hw ↦
      Function.update_of_ne (Nat.ne_of_lt hw) _ _
    have hva' : σ a.var = φ.eval v := (hσ_lt a.var hva).trans hσ₁_var
    have hxn : σ a.next = !(φ.eval v) := Function.update_self a.next _ σ₁
    refine ⟨σ, fun w hw ↦ (hσ_lt w (Nat.lt_of_lt_of_le hw hka)).trans (hσ₁_eq w hw), ?_, ?_⟩
    · simp only [tseytinClauses, CNF.eval_append, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
          Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true]
        change ((σ a.next == false || σ a.var == false) = true ∧
          (σ a.next == true || σ a.var == true) = true)
        rw [hva', hxn]
        cases φ.eval v <;> decide
      · rw [CNF.eval_congr (fun w hw ↦ hσ_lt w (hca w hw))]
        exact hσ₁_eval
    · exact hxn
  | and φ ψ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁_eq, hσ₁_eval, hσ₁_var⟩ := ih₁ k acc σ₀ hn hv hacc_vars hacc_eval
    obtain ⟨hka, hva, hca⟩ := tseytinClauses_bounds φ k acc hn hacc_vars
    have hv₁ : ∀ i : Fin n, σ₁ i.val = v i :=
      fun i ↦ (hσ₁_eq i.val (Nat.lt_of_lt_of_le i.isLt hn)).trans (hv i)
    obtain ⟨σ₂, hσ₂_eq, hσ₂_eval, hσ₂_var⟩ :=
      ih₂ (tseytinClauses φ k acc).next (tseytinClauses φ k acc).clauses σ₁
        (Nat.le_trans hn hka) hv₁ hca hσ₁_eval
    obtain ⟨hab, hvb, hcb⟩ :=
      tseytinClauses_bounds ψ (tseytinClauses φ k acc).next (tseytinClauses φ k acc).clauses
        (Nat.le_trans hn hka) hca
    let a := tseytinClauses φ k acc
    let b := tseytinClauses ψ a.next a.clauses
    let σ : ℕ → Bool := Function.update σ₂ b.next (φ.eval v && ψ.eval v)
    have hσ_lt : ∀ w < b.next, σ w = σ₂ w := fun w hw ↦
      Function.update_of_ne (Nat.ne_of_lt hw) _ _
    have hva' : σ a.var = φ.eval v :=
      (hσ_lt a.var (Nat.lt_of_lt_of_le hva hab)).trans ((hσ₂_eq a.var hva).trans hσ₁_var)
    have hvb' : σ b.var = ψ.eval v := (hσ_lt b.var hvb).trans hσ₂_var
    have hxn : σ b.next = (φ.eval v && ψ.eval v) := Function.update_self b.next _ σ₂
    refine ⟨σ, fun w hw ↦ ?_, ?_, hxn⟩
    · exact (hσ_lt w (Nat.lt_of_lt_of_le hw (Nat.le_trans hka hab))).trans
        ((hσ₂_eq w (Nat.lt_of_lt_of_le hw hka)).trans (hσ₁_eq w hw))
    · simp only [tseytinClauses, CNF.eval_append, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
          Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true]
        change ((σ b.next == false || σ a.var == true) = true ∧
          (σ b.next == false || σ b.var == true) = true ∧
          (σ b.next == true || (σ a.var == false || σ b.var == false)) = true)
        rw [hva', hvb', hxn]
        cases φ.eval v <;> cases ψ.eval v <;> decide
      · rw [CNF.eval_congr (fun w hw ↦ hσ_lt w (hcb w hw))]
        exact hσ₂_eval
  | or φ ψ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁_eq, hσ₁_eval, hσ₁_var⟩ := ih₁ k acc σ₀ hn hv hacc_vars hacc_eval
    obtain ⟨hka, hva, hca⟩ := tseytinClauses_bounds φ k acc hn hacc_vars
    have hv₁ : ∀ i : Fin n, σ₁ i.val = v i :=
      fun i ↦ (hσ₁_eq i.val (Nat.lt_of_lt_of_le i.isLt hn)).trans (hv i)
    obtain ⟨σ₂, hσ₂_eq, hσ₂_eval, hσ₂_var⟩ :=
      ih₂ (tseytinClauses φ k acc).next (tseytinClauses φ k acc).clauses σ₁
        (Nat.le_trans hn hka) hv₁ hca hσ₁_eval
    obtain ⟨hab, hvb, hcb⟩ :=
      tseytinClauses_bounds ψ (tseytinClauses φ k acc).next (tseytinClauses φ k acc).clauses
        (Nat.le_trans hn hka) hca
    let a := tseytinClauses φ k acc
    let b := tseytinClauses ψ a.next a.clauses
    let σ : ℕ → Bool := Function.update σ₂ b.next (φ.eval v || ψ.eval v)
    have hσ_lt : ∀ w < b.next, σ w = σ₂ w := fun w hw ↦
      Function.update_of_ne (Nat.ne_of_lt hw) _ _
    have hva' : σ a.var = φ.eval v :=
      (hσ_lt a.var (Nat.lt_of_lt_of_le hva hab)).trans ((hσ₂_eq a.var hva).trans hσ₁_var)
    have hvb' : σ b.var = ψ.eval v := (hσ_lt b.var hvb).trans hσ₂_var
    have hxn : σ b.next = (φ.eval v || ψ.eval v) := Function.update_self b.next _ σ₂
    refine ⟨σ, fun w hw ↦ ?_, ?_, hxn⟩
    · exact (hσ_lt w (Nat.lt_of_lt_of_le hw (Nat.le_trans hka hab))).trans
        ((hσ₂_eq w (Nat.lt_of_lt_of_le hw hka)).trans (hσ₁_eq w hw))
    · simp only [tseytinClauses, CNF.eval_append, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
          Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true]
        change ((σ b.next == true || σ a.var == false) = true ∧
          (σ b.next == true || σ b.var == false) = true ∧
          (σ b.next == false || (σ a.var == true || σ b.var == true)) = true)
        rw [hva', hvb', hxn]
        cases φ.eval v <;> cases ψ.eval v <;> decide
      · rw [CNF.eval_congr (fun w hw ↦ hσ_lt w (hcb w hw))]
        exact hσ₂_eval
  | imp φ ψ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁_eq, hσ₁_eval, hσ₁_var⟩ := ih₁ k acc σ₀ hn hv hacc_vars hacc_eval
    obtain ⟨hka, hva, hca⟩ := tseytinClauses_bounds φ k acc hn hacc_vars
    have hv₁ : ∀ i : Fin n, σ₁ i.val = v i :=
      fun i ↦ (hσ₁_eq i.val (Nat.lt_of_lt_of_le i.isLt hn)).trans (hv i)
    obtain ⟨σ₂, hσ₂_eq, hσ₂_eval, hσ₂_var⟩ :=
      ih₂ (tseytinClauses φ k acc).next (tseytinClauses φ k acc).clauses σ₁
        (Nat.le_trans hn hka) hv₁ hca hσ₁_eval
    obtain ⟨hab, hvb, hcb⟩ :=
      tseytinClauses_bounds ψ (tseytinClauses φ k acc).next (tseytinClauses φ k acc).clauses
        (Nat.le_trans hn hka) hca
    let a := tseytinClauses φ k acc
    let b := tseytinClauses ψ a.next a.clauses
    let σ : ℕ → Bool := Function.update σ₂ b.next (!(φ.eval v) || ψ.eval v)
    have hσ_lt : ∀ w < b.next, σ w = σ₂ w := fun w hw ↦
      Function.update_of_ne (Nat.ne_of_lt hw) _ _
    have hva' : σ a.var = φ.eval v :=
      (hσ_lt a.var (Nat.lt_of_lt_of_le hva hab)).trans ((hσ₂_eq a.var hva).trans hσ₁_var)
    have hvb' : σ b.var = ψ.eval v := (hσ_lt b.var hvb).trans hσ₂_var
    have hxn : σ b.next = (!(φ.eval v) || ψ.eval v) := Function.update_self b.next _ σ₂
    refine ⟨σ, fun w hw ↦ ?_, ?_, hxn⟩
    · exact (hσ_lt w (Nat.lt_of_lt_of_le hw (Nat.le_trans hka hab))).trans
        ((hσ₂_eq w (Nat.lt_of_lt_of_le hw hka)).trans (hσ₁_eq w hw))
    · simp only [tseytinClauses, CNF.eval_append, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
          Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true]
        change ((σ b.next == true || σ a.var == true) = true ∧
          (σ b.next == true || σ b.var == false) = true ∧
          (σ b.next == false || (σ a.var == false || σ b.var == true)) = true)
        rw [hva', hvb', hxn]
        cases φ.eval v <;> cases ψ.eval v <;> decide
      · rw [CNF.eval_congr (fun w hw ↦ hσ_lt w (hcb w hw))]
        exact hσ₂_eval
  | iff φ ψ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁_eq, hσ₁_eval, hσ₁_var⟩ := ih₁ k acc σ₀ hn hv hacc_vars hacc_eval
    obtain ⟨hka, hva, hca⟩ := tseytinClauses_bounds φ k acc hn hacc_vars
    have hv₁ : ∀ i : Fin n, σ₁ i.val = v i :=
      fun i ↦ (hσ₁_eq i.val (Nat.lt_of_lt_of_le i.isLt hn)).trans (hv i)
    obtain ⟨σ₂, hσ₂_eq, hσ₂_eval, hσ₂_var⟩ :=
      ih₂ (tseytinClauses φ k acc).next (tseytinClauses φ k acc).clauses σ₁
        (Nat.le_trans hn hka) hv₁ hca hσ₁_eval
    obtain ⟨hab, hvb, hcb⟩ :=
      tseytinClauses_bounds ψ (tseytinClauses φ k acc).next (tseytinClauses φ k acc).clauses
        (Nat.le_trans hn hka) hca
    let a := tseytinClauses φ k acc
    let b := tseytinClauses ψ a.next a.clauses
    let σ : ℕ → Bool := Function.update σ₂ b.next (φ.eval v == ψ.eval v)
    have hσ_lt : ∀ w < b.next, σ w = σ₂ w := fun w hw ↦
      Function.update_of_ne (Nat.ne_of_lt hw) _ _
    have hva' : σ a.var = φ.eval v :=
      (hσ_lt a.var (Nat.lt_of_lt_of_le hva hab)).trans ((hσ₂_eq a.var hva).trans hσ₁_var)
    have hvb' : σ b.var = ψ.eval v := (hσ_lt b.var hvb).trans hσ₂_var
    have hxn : σ b.next = (φ.eval v == ψ.eval v) := Function.update_self b.next _ σ₂
    refine ⟨σ, fun w hw ↦ ?_, ?_, hxn⟩
    · exact (hσ_lt w (Nat.lt_of_lt_of_le hw (Nat.le_trans hka hab))).trans
        ((hσ₂_eq w (Nat.lt_of_lt_of_le hw hka)).trans (hσ₁_eq w hw))
    · simp only [tseytinClauses, CNF.eval_append, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
          Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true]
        change ((σ b.next == false || (σ a.var == false || σ b.var == true)) = true ∧
          (σ b.next == false || (σ a.var == true || σ b.var == false)) = true ∧
          (σ b.next == true || (σ a.var == false || σ b.var == false)) = true ∧
          (σ b.next == true || (σ a.var == true || σ b.var == true)) = true)
        rw [hva', hvb', hxn]
        cases φ.eval v <;> cases ψ.eval v <;> decide
      · rw [CNF.eval_congr (fun w hw ↦ hσ_lt w (hcb w hw))]
        exact hσ₂_eval

/-- Every satisfying assignment of `φ.tseytinNumberedCNF` restricts to a satisfying assignment
of `φ`. -/
theorem eval_of_eval_tseytinNumberedCNF {n : ℕ} {σ : ℕ → Bool} {φ : PLFormula (Fin n)}
    (h : φ.tseytinNumberedCNF.eval σ = true) :
    φ.eval (fun i : Fin n ↦ σ i.val) = true := by
  simp only [tseytinNumberedCNF, CNF.eval_cons, Clause.eval_cons, Literal.eval_mk,
    Clause.eval_nil, Bool.or_false, beq_iff_eq, Bool.and_eq_true] at h
  exact (eval_tseytinClauses_sound φ n [] h.2).2.symm.trans h.1

/-- **Equisatisfiability of the numbered Tseytin transformation** (`lap tseytin`,
`main.tex:203-204, 249`). -/
theorem satisfiable_tseytinNumberedCNF_iff {n : ℕ} (φ : PLFormula (Fin n)) :
    φ.tseytinNumberedCNF.Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨fun i ↦ σ i.val, eval_of_eval_tseytinNumberedCNF hσ⟩
  · rintro ⟨v, hv⟩
    let σ₀ : ℕ → Bool := fun w ↦ if h : w < n then v ⟨w, h⟩ else false
    obtain ⟨σ, _, hclauses, hvar⟩ :=
      eval_tseytinClauses_complete v φ n [] σ₀ le_rfl (fun i ↦ by simp [σ₀])
        (by simp [CNF.vars]) rfl
    refine ⟨σ, ?_⟩
    simp [tseytinNumberedCNF, hclauses, hvar, hv]

private theorem length_tseytinClauses_le {n : ℕ} (φ : PLFormula (Fin n)) (k : ℕ) (acc : CNF ℕ) :
    (tseytinClauses φ k acc).clauses.length ≤ 4 * φ.size + acc.length := by
  induction φ generalizing k acc with
  | atom _ => simp [tseytinClauses, size]
  | falsum | verum => simp [tseytinClauses, size]
  | neg φ ih =>
    have h₁ := ih k acc
    simp only [tseytinClauses, List.length_append, List.length_cons, List.length_nil, size]
    omega
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ | iff φ ψ ih₁ ih₂ =>
    have h₁ := ih₁ k acc
    have h₂ := ih₂ (tseytinClauses φ k acc).next (tseytinClauses φ k acc).clauses
    simp only [tseytinClauses, List.length_append, List.length_cons, List.length_nil, size]
    omega

/-- **Linear clause-count bound for `tseytinNumberedCNF`**: at most `4 · φ.size + 1` clauses. -/
theorem length_tseytinNumberedCNF_le {n : ℕ} (φ : PLFormula (Fin n)) :
    φ.tseytinNumberedCNF.length ≤ 4 * φ.size + 1 := by
  have h := length_tseytinClauses_le φ n []
  simp only [tseytinNumberedCNF, List.length_cons, List.length_nil, Nat.add_zero] at h ⊢
  omega

/-- LAP's `tseytin | dpll` / `sat -alg dpll` satisfiability pipeline (`main.tex:204-213, 361`),
built directly on `Cslib.Algorithms.Lean.DPLL.solve`. -/
def satDPLL {n : ℕ} (φ : PLFormula (Fin n)) : Bool :=
  (Cslib.Algorithms.Lean.DPLL.solve φ.tseytinNumberedCNF).isSat

/-- **Soundness and completeness of `lap tseytin | lap dpll`**: `satDPLL` decides satisfiability. -/
theorem satDPLL_eq_true_iff {n : ℕ} (φ : PLFormula (Fin n)) :
    φ.satDPLL = true ↔ φ.Satisfiable := by
  rw [satDPLL, Cslib.Algorithms.Lean.DPLL.isSat_solve_iff, satisfiable_tseytinNumberedCNF_iff]

/-- LAP's `valid` decision procedure (`main.tex:252, 362-364`) via `satDPLL` on `¬φ`. -/
def validDPLL {n : ℕ} (φ : PLFormula (Fin n)) : Bool :=
  !(neg φ).satDPLL

/-- **Soundness and completeness of `lap valid`**: `validDPLL` decides propositional validity. -/
theorem validDPLL_eq_true_iff {n : ℕ} (φ : PLFormula (Fin n)) :
    φ.validDPLL = true ↔ φ.Valid := by
  rw [validDPLL, Bool.not_eq_true', Bool.eq_false_iff, valid_iff_not_satisfiable_neg,
    ← satDPLL_eq_true_iff]

/-- LAP's `equiv` decision procedure (`main.tex:253, 362-364`) via `validDPLL` on `φ ↔ ψ`. -/
def equivDPLL {n : ℕ} (φ ψ : PLFormula (Fin n)) : Bool :=
  (iff φ ψ).validDPLL

/-- **Soundness and completeness of `lap equiv`**: `equivDPLL` decides semantic equivalence. -/
theorem equivDPLL_eq_true_iff {n : ℕ} (φ ψ : PLFormula (Fin n)) :
    φ.equivDPLL ψ = true ↔ φ.Equiv ψ := by
  rw [equivDPLL, validDPLL_eq_true_iff, equiv_iff_valid_iff]

/-! ### Brute-Force SAT (`lap sat -alg brute`, Section 2.5) -/

/-- Brute-force satisfiability solver (`lap sat -alg brute`, `main.tex:349-360`), enumerating all
`2 ^ k` truth assignments over the distinct propositions occurring in `φ` using
`Cslib.Logic.PL.bitsAssignment`. -/
def satBrute [DecidableEq Atom] (φ : PLFormula Atom) : Bool :=
  let vs := φ.atoms.eraseDups
  (List.range (2 ^ vs.length)).any fun i ↦ φ.eval (bitsAssignment vs i)

/-- **Soundness and completeness of `lap sat -alg brute`**: brute-force enumeration over the
occurring propositions decides satisfiability. -/
theorem satBrute_eq_true_iff [DecidableEq Atom] (φ : PLFormula Atom) :
    φ.satBrute = true ↔ φ.Satisfiable := by
  simp only [satBrute, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨bitsAssignment φ.atoms.eraseDups i, hi⟩
  · rintro ⟨v, hv⟩
    obtain ⟨i, hi, hagree⟩ := exists_lt_two_pow_bitsAssignment_eq (vs := φ.atoms.eraseDups) v
    refine ⟨i, hi, ?_⟩
    rw [eval_congr (fun x hx ↦ hagree x (List.mem_eraseDups.2 hx))]
    exact hv

/-- Agreement between LAP's two SAT algorithms (`brute` and `dpll`, `main.tex:350-362`). -/
theorem satBrute_eq_satDPLL {n : ℕ} (φ : PLFormula (Fin n)) :
    φ.satBrute = φ.satDPLL := by
  rw [Bool.eq_iff_iff, satBrute_eq_true_iff, satDPLL_eq_true_iff]

/-! ### Worked Examples from Sections 1–2 of `arXiv:2607.08000` -/

/-- The shell-pipeline example formula `(p ↔ q) ∧ ¬(q ↔ p)` (`main.tex:209-210`). -/
def exampleIffContra : PLFormula (Fin 2) :=
  and (iff (atom 0) (atom 1)) (neg (iff (atom 1) (atom 0)))

/-- `(p ↔ q) ∧ ¬(q ↔ p)` is unsatisfiable (`main.tex:209-213`). -/
theorem not_satisfiable_exampleIffContra : ¬ exampleIffContra.Satisfiable := by
  rintro ⟨v, hv⟩
  simp only [exampleIffContra, eval_and, eval_neg, eval_iff, eval_atom] at hv
  revert hv
  cases v 0 <;> cases v 1 <;> decide

/-- `lap tseytin | lap dpll` reports `false` on `(p ↔ q) ∧ ¬(q ↔ p)` (`main.tex:209-210`). -/
theorem satDPLL_exampleIffContra : exampleIffContra.satDPLL = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact not_satisfiable_exampleIffContra ((satDPLL_eq_true_iff exampleIffContra).1 h)

/-- The CNF example input `¬(¬p → ¬q) ∨ r` (`main.tex:320-321`). -/
def exampleCnfInput : PLFormula (Fin 3) :=
  or (neg (imp (neg (atom 0)) (neg (atom 1)))) (atom 2)

/-- The CNF example output `(¬p ∨ r) ∧ (q ∨ r)` (`main.tex:321`). -/
def exampleCnfOutput : PLFormula (Fin 3) :=
  and (or (neg (atom 0)) (atom 2)) (or (atom 1) (atom 2))

/-- `¬(¬p → ¬q) ∨ r` is semantically equivalent to `(¬p ∨ r) ∧ (q ∨ r)` (`main.tex:320-321`). -/
theorem equiv_exampleCnf : exampleCnfInput.Equiv exampleCnfOutput := by
  intro v
  simp only [exampleCnfInput, exampleCnfOutput, eval_or, eval_neg, eval_imp, eval_and, eval_atom]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

/-- The DPLL/brute-force example formula `(p ∨ q) ∧ ¬p` (`main.tex:332-359`). -/
def exampleDpllFormula : PLFormula (Fin 2) :=
  and (or (atom 0) (atom 1)) (neg (atom 0))

/-- The structured CNF `{[¬p], [p, q]}` shown by `lap dpll -v` (`main.tex:334`). -/
def exampleDpllCNF : CNF ℕ :=
  [[(0, false)], [(0, true), (1, true)]]

/-- Model `{q}` satisfies `(p ∨ q) ∧ ¬p` (`main.tex:344, 358-359`). -/
theorem evalSet_exampleDpllFormula :
    exampleDpllFormula.evalSet ({1} : Finset (Fin 2)) = true := by
  decide

/-- Every model of `(p ∨ q) ∧ ¬p` over `{p, q}` sets `p = false` and `q = true`
(`main.tex:335-359`). -/
theorem eval_exampleDpllFormula_iff (v : Fin 2 → Bool) :
    exampleDpllFormula.eval v = true ↔ v 0 = false ∧ v 1 = true := by
  simp only [exampleDpllFormula, eval_and, eval_or, eval_neg, eval_atom]
  cases v 0 <;> cases v 1 <;> decide

/-- `Cslib.Algorithms.Lean.DPLL.solve` finds a satisfying model of `{[¬p], [p, q]}` assigning
`p = false` and `q = true` (`main.tex:332-344`). -/
theorem dpll_exampleDpllCNF :
    ∃ σ : ℕ → Bool,
      Cslib.Algorithms.Lean.DPLL.solve exampleDpllCNF = .sat σ ∧
      σ 0 = false ∧ σ 1 = true := by
  have hsat : exampleDpllCNF.Satisfiable :=
    ⟨fun k ↦ decide (k = 1), by decide⟩
  cases hres : Cslib.Algorithms.Lean.DPLL.solve exampleDpllCNF with
  | sat σ =>
    have hσ := Cslib.Algorithms.Lean.DPLL.solve_sat hres
    simp only [exampleDpllCNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true] at hσ
    have h01 : σ 0 = false ∧ σ 1 = true := by
      revert hσ
      cases σ 0 <;> cases σ 1 <;> decide
    exact ⟨σ, rfl, h01⟩
  | unsat cert =>
    have hfalse : (Cslib.Algorithms.Lean.DPLL.solve exampleDpllCNF).isSat = true :=
      (Cslib.Algorithms.Lean.DPLL.isSat_solve_iff exampleDpllCNF).2 hsat
    rw [hres] at hfalse
    cases hfalse

end PLFormula

end Papers.arxiv_2607_08000
