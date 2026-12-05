module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Namachivayam, "Topological
   Semantics for Common Inductive Knowledge", arXiv:2602.06927 (v3),
   https://arxiv.org/abs/2602.06927v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Nontrivial.Defs

import Mathlib.Tactic.Tauto

/-!
# Epistemic Inductive Knowledge Syntax and Deductive Systems (`arXiv:2602.06927v3`)

This module formalizes Section 5 (Syntax, primitive axiom schemas, and primitive inference rules)
and the derived syntactic rules of Section 2 (Pre-Theory) from Siddharth Namachivayam,
*Topological Semantics for Common Inductive Knowledge* (`arXiv:2602.06927v3`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2602_06927.Formula`: inductive syntax for the multi-agent epistemic language
  with propositional variables, classical connectives, reason simpliciter $\mathbb{R}_i \varphi$,
  indication $\mathbb{I}_{i@\varphi_1} \varphi_2$, witness-based reason
  $\mathbb{B}_{i@\varphi_1} \varphi_2$, some true reason $\mathbb{S}_i \varphi$, generation of
  common inductive knowledge $\mathbb{G}_{\varphi_1} \varphi_2$, and common inductive knowledge
  $\mathbb{C}\varphi$.
- `Papers.arxiv_2602_06927.Formula.conjList`, `Papers.arxiv_2602_06927.Formula.conjAgents`:
  finite conjunctions over lists of formulas and lists of agents.
- `Papers.arxiv_2602_06927.Formula.propEval`,
  `Papers.arxiv_2602_06927.Formula.IsPropTautology`: classical propositional evaluation treating
  atoms and modal formulas as propositional letters, and propositional tautologies.
- `Papers.arxiv_2602_06927.OriginalAxiom`, `Papers.arxiv_2602_06927.OriginalDerives`:
  literal axiom schemas (including the biconditional $\mathbf{Ax}_{\mathsf{R}}$) and deductive
  system from Section 5 (`example.tex:628–686`), together with modus ponens.
- `Papers.arxiv_2602_06927.RepairedAxiom`, `Papers.arxiv_2602_06927.RepairedDerives`:
  repaired deductive system replacing $\mathbf{Ax}_{\mathsf{R}}$ with its sound forward
  implication $\mathbb{R}_i \varphi \to \mathbb{R}_i \mathbb{R}_i \varphi$ (`axRImp`), along with
  the inclusion `repairedDerives_le_originalDerives` and all derived syntactic rules from
  Section 2 (`example.tex:115–229`).

## Formalization notes

- **Forward implication in $\mathbf{Ax}_{\mathsf{R}}$ (`example.tex:632, 693–697`,
  `arXiv:2602.06927v3`)**: In `arXiv:2602.06927v3`, the schema $\mathbf{Ax}_{\mathsf{R}}$ is
  stated as a biconditional
  $\mathbb{R}_i \varphi \leftrightarrow \mathbb{R}_i \mathbb{R}_i \varphi$. Its backward direction
  fails in general when switching tolerance satisfies $n_i \ge 1$. Accordingly, `OriginalAxiom`
  and `OriginalDerives` record the literal biconditional schema, while `RepairedAxiom` and
  `RepairedDerives` restrict `axRImp` to the sound forward implication
  $\mathbb{R}_i \varphi \to \mathbb{R}_i \mathbb{R}_i \varphi$, which suffices for every derived
  rule of Section 2.
-/

public section

namespace Papers.arxiv_2602_06927

universe u v

/-! ### Epistemic Language Syntax (`example.tex:587–609`) -/

/-- Formulas of the epistemic inductive knowledge language $\mathcal{L}$ over propositional
variables `PropVar` and agents `Agent`. -/
inductive Formula (PropVar : Type u) (Agent : Type v) : Type (max u v)
  /-- Propositional variable $p \in \mathrm{PROP}$. -/
  | var : PropVar → Formula PropVar Agent
  /-- Truth constant $\top$. -/
  | top : Formula PropVar Agent
  /-- Falsum $\bot$. -/
  | bot : Formula PropVar Agent
  /-- Negation $\neg \varphi$. -/
  | neg : Formula PropVar Agent → Formula PropVar Agent
  /-- Conjunction $\varphi_1 \land \varphi_2$. -/
  | and : Formula PropVar Agent → Formula PropVar Agent → Formula PropVar Agent
  /-- Disjunction $\varphi_1 \lor \varphi_2$. -/
  | or : Formula PropVar Agent → Formula PropVar Agent → Formula PropVar Agent
  /-- Material implication $\varphi_1 \to \varphi_2$. -/
  | imp : Formula PropVar Agent → Formula PropVar Agent → Formula PropVar Agent
  /-- Material biconditional $\varphi_1 \leftrightarrow \varphi_2$. -/
  | iff : Formula PropVar Agent → Formula PropVar Agent → Formula PropVar Agent
  /-- Reason simpliciter $\mathbb{R}_i \varphi$. -/
  | reason : Agent → Formula PropVar Agent → Formula PropVar Agent
  /-- Indication $\mathbb{I}_{i@\varphi_1} \varphi_2$ ("$\varphi_1$ indicates to $i$ that
  $\varphi_2$"). -/
  | indicates : Agent → Formula PropVar Agent → Formula PropVar Agent → Formula PropVar Agent
  /-- Witness-based reason $\mathbb{B}_{i@\varphi_1} \varphi_2$ ("$i$ has $\varphi_1$ as reason
  to believe $\varphi_2$"). -/
  | hasReason : Agent → Formula PropVar Agent → Formula PropVar Agent → Formula PropVar Agent
  /-- Some true reason $\mathbb{S}_i \varphi$ ("$i$ has some true reason to believe
  $\varphi$"). -/
  | someTrueReason : Agent → Formula PropVar Agent → Formula PropVar Agent
  /-- Common inductive knowledge generation $\mathbb{G}_{\varphi_1} \varphi_2$. -/
  | generatesCIK : Formula PropVar Agent → Formula PropVar Agent → Formula PropVar Agent
  /-- Common inductive knowledge $\mathbb{C}\varphi$. -/
  | commonIK : Formula PropVar Agent → Formula PropVar Agent
  deriving DecidableEq

namespace Formula

/-- Default formula $\top$. -/
instance instInhabited (PropVar : Type u) (Agent : Type v) :
    Inhabited (Formula PropVar Agent) := ⟨.top⟩

/-- The formula type is nontrivial ($\top \ne \bot$). -/
instance instNontrivial (PropVar : Type u) (Agent : Type v) :
    Nontrivial (Formula PropVar Agent) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {PropVar : Type u} {Agent : Type v}

/-! ### Finite Conjunctions over Lists and Agent Enumerations -/

/-- Finite conjunction of a list of formulas, defaulting to $\top$ on the empty list. -/
def conjList : List (Formula PropVar Agent) → Formula PropVar Agent
  | [] => .top
  | φ :: l => φ.and (conjList l)

/-- Definitional expansion of `Formula.conjList`. -/
theorem conjList_def :
    (conjList : List (Formula PropVar Agent) → Formula PropVar Agent) =
      fun l ↦ match l with | [] => .top | φ :: tl => φ.and (conjList tl) := by
  funext l; cases l <;> rfl

/-- Empty list conjunction equals $\top$. -/
@[simp, grind =] theorem conjList_nil :
    conjList ([] : List (Formula PropVar Agent)) = .top := by rfl

/-- Conjunction over a cons list unfolds to binary conjunction. -/
@[simp, grind =] theorem conjList_cons (φ : Formula PropVar Agent)
    (l : List (Formula PropVar Agent)) :
    conjList (φ :: l) = φ.and (conjList l) := by rfl

/-- Conjunction $\bigwedge_{i \in \mathrm{agents}} f(i)$ over an explicit list of agents. -/
def conjAgents (agents : List Agent) (f : Agent → Formula PropVar Agent) :
    Formula PropVar Agent :=
  conjList (agents.map f)

/-- Definitional expansion of `Formula.conjAgents`. -/
theorem conjAgents_def :
    (conjAgents : List Agent → (Agent → Formula PropVar Agent) → Formula PropVar Agent) =
      fun agents f ↦ conjList (agents.map f) := by rfl

/-- Evaluation of `Formula.conjAgents` in terms of `Formula.conjList`. -/
@[simp, grind =] theorem conjAgents_apply (agents : List Agent)
    (f : Agent → Formula PropVar Agent) :
    conjAgents agents f = conjList (agents.map f) := by rfl

/-- Conjunction over an empty agent list equals $\top$. -/
theorem conjAgents_nil (f : Agent → Formula PropVar Agent) :
    conjAgents ([] : List Agent) f = .top := by rfl

/-- Conjunction over a cons agent list unfolds to binary conjunction. -/
theorem conjAgents_cons (i : Agent) (agents : List Agent)
    (f : Agent → Formula PropVar Agent) :
    conjAgents (i :: agents) f = (f i).and (conjAgents agents f) := by rfl

/-! ### Classical Propositional Tautologies (`example.tex:628`) -/

/-- Classical propositional evaluation of a formula under `val : Formula PropVar Agent → Prop`,
treating propositional variables and modal formulas as opaque propositional letters. -/
def propEval (val : Formula PropVar Agent → Prop) : Formula PropVar Agent → Prop
  | .var p => val (.var p)
  | .top => True
  | .bot => False
  | .neg φ => ¬ propEval val φ
  | .and φ ψ => propEval val φ ∧ propEval val ψ
  | .or φ ψ => propEval val φ ∨ propEval val ψ
  | .imp φ ψ => propEval val φ → propEval val ψ
  | .iff φ ψ => propEval val φ ↔ propEval val ψ
  | .reason i φ => val (.reason i φ)
  | .indicates i φ ψ => val (.indicates i φ ψ)
  | .hasReason i φ ψ => val (.hasReason i φ ψ)
  | .someTrueReason i φ => val (.someTrueReason i φ)
  | .generatesCIK φ ψ => val (.generatesCIK φ ψ)
  | .commonIK φ => val (.commonIK φ)

/-- Definitional expansion of `Formula.propEval`. -/
theorem propEval_def :
    (propEval : (Formula PropVar Agent → Prop) → Formula PropVar Agent → Prop) =
      fun val φ ↦ match φ with
        | .var p => val (.var p)
        | .top => True
        | .bot => False
        | .neg ψ => ¬ propEval val ψ
        | .and ψ χ => propEval val ψ ∧ propEval val χ
        | .or ψ χ => propEval val ψ ∨ propEval val χ
        | .imp ψ χ => propEval val ψ → propEval val χ
        | .iff ψ χ => propEval val ψ ↔ propEval val χ
        | .reason i ψ => val (.reason i ψ)
        | .indicates i ψ χ => val (.indicates i ψ χ)
        | .hasReason i ψ χ => val (.hasReason i ψ χ)
        | .someTrueReason i ψ => val (.someTrueReason i ψ)
        | .generatesCIK ψ χ => val (.generatesCIK ψ χ)
        | .commonIK ψ => val (.commonIK ψ) := by
  funext val φ; cases φ <;> rfl

/-- Propositional evaluation of a variable. -/
@[simp, grind =] theorem propEval_var (val : Formula PropVar Agent → Prop) (p : PropVar) :
    propEval val (.var p : Formula PropVar Agent) ↔ val (.var p) := by rfl

/-- Propositional evaluation of $\top$. -/
@[simp, grind =] theorem propEval_top (val : Formula PropVar Agent → Prop) :
    propEval val (.top : Formula PropVar Agent) ↔ True := by rfl

/-- Propositional evaluation of $\bot$. -/
@[simp, grind =] theorem propEval_bot (val : Formula PropVar Agent → Prop) :
    propEval val (.bot : Formula PropVar Agent) ↔ False := by rfl

/-- Propositional evaluation of negation. -/
@[simp, grind =] theorem propEval_neg (val : Formula PropVar Agent → Prop)
    (φ : Formula PropVar Agent) :
    propEval val φ.neg ↔ ¬ propEval val φ := by rfl

/-- Propositional evaluation of conjunction. -/
@[simp, grind =] theorem propEval_and (val : Formula PropVar Agent → Prop)
    (φ ψ : Formula PropVar Agent) :
    propEval val (φ.and ψ) ↔ propEval val φ ∧ propEval val ψ := by rfl

/-- Propositional evaluation of disjunction. -/
@[simp, grind =] theorem propEval_or (val : Formula PropVar Agent → Prop)
    (φ ψ : Formula PropVar Agent) :
    propEval val (φ.or ψ) ↔ propEval val φ ∨ propEval val ψ := by rfl

/-- Propositional evaluation of implication. -/
@[simp, grind =] theorem propEval_imp (val : Formula PropVar Agent → Prop)
    (φ ψ : Formula PropVar Agent) :
    propEval val (φ.imp ψ) ↔ (propEval val φ → propEval val ψ) := by rfl

/-- Propositional evaluation of biconditional. -/
@[simp, grind =] theorem propEval_iff (val : Formula PropVar Agent → Prop)
    (φ ψ : Formula PropVar Agent) :
    propEval val (φ.iff ψ) ↔ (propEval val φ ↔ propEval val ψ) := by rfl

/-- Propositional evaluation of $\mathbb{R}_i \varphi$. -/
@[simp, grind =] theorem propEval_reason (val : Formula PropVar Agent → Prop)
    (i : Agent) (φ : Formula PropVar Agent) :
    propEval val (.reason i φ) ↔ val (.reason i φ) := by rfl

/-- Propositional evaluation of $\mathbb{I}_{i@\varphi_1} \varphi_2$. -/
@[simp, grind =] theorem propEval_indicates (val : Formula PropVar Agent → Prop)
    (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    propEval val (.indicates i φ₁ φ₂) ↔ val (.indicates i φ₁ φ₂) := by rfl

/-- Propositional evaluation of $\mathbb{B}_{i@\varphi_1} \varphi_2$. -/
@[simp, grind =] theorem propEval_hasReason (val : Formula PropVar Agent → Prop)
    (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    propEval val (.hasReason i φ₁ φ₂) ↔ val (.hasReason i φ₁ φ₂) := by rfl

/-- Propositional evaluation of $\mathbb{S}_i \varphi$. -/
@[simp, grind =] theorem propEval_someTrueReason (val : Formula PropVar Agent → Prop)
    (i : Agent) (φ : Formula PropVar Agent) :
    propEval val (.someTrueReason i φ) ↔ val (.someTrueReason i φ) := by rfl

/-- Propositional evaluation of $\mathbb{G}_{\varphi_1} \varphi_2$. -/
@[simp, grind =] theorem propEval_generatesCIK (val : Formula PropVar Agent → Prop)
    (φ₁ φ₂ : Formula PropVar Agent) :
    propEval val (.generatesCIK φ₁ φ₂) ↔ val (.generatesCIK φ₁ φ₂) := by rfl

/-- Propositional evaluation of $\mathbb{C}\varphi$. -/
@[simp, grind =] theorem propEval_commonIK (val : Formula PropVar Agent → Prop)
    (φ : Formula PropVar Agent) :
    propEval val (.commonIK φ) ↔ val (.commonIK φ) := by rfl

/-- Propositional evaluation of a list conjunction. -/
@[simp, grind =] theorem propEval_conjList (val : Formula PropVar Agent → Prop)
    (l : List (Formula PropVar Agent)) :
    propEval val (conjList l) ↔ ∀ φ ∈ l, propEval val φ := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- Propositional evaluation of an agent-indexed conjunction. -/
theorem propEval_conjAgents (val : Formula PropVar Agent → Prop)
    (agents : List Agent) (f : Agent → Formula PropVar Agent) :
    propEval val (conjAgents agents f) ↔ ∀ i ∈ agents, propEval val (f i) := by
  simp

/-- A formula $\varphi$ is a classical propositional tautology if it evaluates to `True` under
every propositional assignment `val : Formula PropVar Agent → Prop`. -/
def IsPropTautology (φ : Formula PropVar Agent) : Prop :=
  ∀ val : Formula PropVar Agent → Prop, φ.propEval val

/-- Definitional expansion of `Formula.IsPropTautology`. -/
theorem isPropTautology_def :
    (IsPropTautology : Formula PropVar Agent → Prop) =
      fun φ ↦ ∀ val : Formula PropVar Agent → Prop, φ.propEval val := by rfl

/-- Characterization of `Formula.IsPropTautology`. -/
@[simp, grind =] theorem isPropTautology_iff {φ : Formula PropVar Agent} :
    IsPropTautology φ ↔ ∀ val : Formula PropVar Agent → Prop, φ.propEval val := by rfl

/-- Modus ponens preserves propositional tautologies. -/
theorem IsPropTautology.mp {φ ψ : Formula PropVar Agent}
    (himp : IsPropTautology (φ.imp ψ)) (hφ : IsPropTautology φ) :
    IsPropTautology ψ :=
  fun val ↦ (propEval_imp val φ ψ).mp (himp val) (hφ val)

end Formula

/-! ### Axiom Schemas (`example.tex:629–683`) -/

variable {PropVar : Type u} {Agent : Type v}

/-- Repaired axiom schemas for the common inductive knowledge logic, replacing the biconditional
$\mathbf{Ax}_{\mathsf{R}}$ with its sound forward implication
$\mathbb{R}_i \varphi \to \mathbb{R}_i \mathbb{R}_i \varphi$ (`axRImp`). -/
inductive RepairedAxiom : Formula PropVar Agent → Prop
  /-- Repaired $\mathbf{Ax}_{\mathsf{R}}^{\to}$:
  $\mathbb{R}_i \varphi \to \mathbb{R}_i \mathbb{R}_i \varphi$. -/
  | axRImp (i : Agent) (φ : Formula PropVar Agent) :
      RepairedAxiom ((Formula.reason i φ).imp (Formula.reason i (Formula.reason i φ)))
  /-- $\mathbf{Ax}_{\mathsf{I1}}$: $\mathbb{I}_{i@\varphi} \varphi$. -/
  | axI1 (i : Agent) (φ : Formula PropVar Agent) :
      RepairedAxiom (Formula.indicates i φ φ)
  /-- $\mathbf{Ax}_{\mathsf{I2}}$:
  $\mathbb{I}_{i@\varphi_1} \mathbb{I}_{i@\varphi_1} \varphi_2 \to
  \mathbb{I}_{i@\varphi_1} \varphi_2$. -/
  | axI2 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      RepairedAxiom
        ((Formula.indicates i φ₁ (Formula.indicates i φ₁ φ₂)).imp (Formula.indicates i φ₁ φ₂))
  /-- $\mathbf{Ax}_{\mathsf{I3}}$:
  $\mathbb{I}_{i@(\mathbb{R}_i \varphi_1)} \varphi_2 \to \mathbb{I}_{i@\varphi_1} \varphi_2$. -/
  | axI3 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      RepairedAxiom
        ((Formula.indicates i (Formula.reason i φ₁) φ₂).imp (Formula.indicates i φ₁ φ₂))
  /-- $\mathbf{Ax}_{\mathsf{I4}}$:
  $\mathbb{I}_{i@\varphi_1} \varphi_2 \to
  \mathbb{I}_{i@\varphi_1} \mathbb{R}_i(\varphi_1 \land \varphi_2)$. -/
  | axI4 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      RepairedAxiom
        ((Formula.indicates i φ₁ φ₂).imp
          (Formula.indicates i φ₁ (Formula.reason i (φ₁.and φ₂))))
  /-- $\mathbf{Ax}_{\mathsf{I5}}$:
  $(\mathbb{I}_{i@\varphi_1} \varphi_2 \land \mathbb{I}_{i@(\varphi_1 \land \varphi_2)}
  \varphi_3) \to \mathbb{I}_{i@\varphi_1} \varphi_3$. -/
  | axI5 (i : Agent) (φ₁ φ₂ φ₃ : Formula PropVar Agent) :
      RepairedAxiom
        (((Formula.indicates i φ₁ φ₂).and (Formula.indicates i (φ₁.and φ₂) φ₃)).imp
          (Formula.indicates i φ₁ φ₃))
  /-- $\mathbf{Ax}_{\mathsf{I6}}$:
  $(\mathbb{I}_{i@\varphi_1} \varphi_2 \land \mathbb{I}_{i@\varphi_1}(\varphi_2 \to \varphi_3))
  \to \mathbb{I}_{i@\varphi_1} \varphi_3$. -/
  | axI6 (i : Agent) (φ₁ φ₂ φ₃ : Formula PropVar Agent) :
      RepairedAxiom
        (((Formula.indicates i φ₁ φ₂).and (Formula.indicates i φ₁ (φ₂.imp φ₃))).imp
          (Formula.indicates i φ₁ φ₃))
  /-- $\mathbf{Ax}_{\mathsf{B1}}$:
  $\mathbb{B}_{i@\varphi_1} \varphi_2 \leftrightarrow
  (\mathbb{R}_i \varphi_1 \land \mathbb{I}_{i@\varphi_1} \varphi_2)$. -/
  | axB1 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      RepairedAxiom
        ((Formula.hasReason i φ₁ φ₂).iff
          ((Formula.reason i φ₁).and (Formula.indicates i φ₁ φ₂)))
  /-- $\mathbf{Ax}_{\mathsf{B2}}$:
  $\mathbb{B}_{i@\varphi_1} \varphi_2 \to \mathbb{R}_i(\varphi_1 \land \varphi_2)$. -/
  | axB2 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      RepairedAxiom ((Formula.hasReason i φ₁ φ₂).imp (Formula.reason i (φ₁.and φ₂)))
  /-- $\mathbf{Ax}_{\mathsf{S1}}$:
  $(\varphi_1 \land \mathbb{B}_{i@\varphi_1} \varphi_2) \to \mathbb{S}_i \varphi_2$. -/
  | axS1 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      RepairedAxiom ((φ₁.and (Formula.hasReason i φ₁ φ₂)).imp (Formula.someTrueReason i φ₂))
  /-- $\mathbf{Ax}_{\mathsf{S2}}$: $\mathbb{S}_i \varphi \to \varphi$. -/
  | axS2 (i : Agent) (φ : Formula PropVar Agent) :
      RepairedAxiom ((Formula.someTrueReason i φ).imp φ)
  /-- $\mathbf{Ax}_{\mathsf{S3}}$:
  $\mathbb{S}_i \varphi \leftrightarrow \mathbb{S}_i \mathbb{S}_i \varphi$. -/
  | axS3 (i : Agent) (φ : Formula PropVar Agent) :
      RepairedAxiom
        ((Formula.someTrueReason i φ).iff (Formula.someTrueReason i (Formula.someTrueReason i φ)))
  /-- $\mathbf{Ax}_{\mathsf{S4}}$:
  $(\mathbb{S}_i \varphi_1 \land \mathbb{S}_i \varphi_2) \leftrightarrow
  \mathbb{S}_i(\varphi_1 \land \varphi_2)$. -/
  | axS4 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      RepairedAxiom
        (((Formula.someTrueReason i φ₁).and (Formula.someTrueReason i φ₂)).iff
          (Formula.someTrueReason i (φ₁.and φ₂)))
  /-- $\mathbf{Ax}_{\mathsf{G1}}$:
  $\mathbb{G}_{\varphi_1} \varphi_2 \to \mathbb{B}_{i@\varphi_1} \varphi_2$. -/
  | axG1 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      RepairedAxiom ((Formula.generatesCIK φ₁ φ₂).imp (Formula.hasReason i φ₁ φ₂))
  /-- $\mathbf{Ax}_{\mathsf{G2}}$:
  $\mathbb{G}_{\varphi_1} \varphi_2 \to
  \mathbb{B}_{i@\varphi_1} \mathbb{G}_{\varphi_1} \varphi_2$. -/
  | axG2 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      RepairedAxiom
        ((Formula.generatesCIK φ₁ φ₂).imp
          (Formula.hasReason i φ₁ (Formula.generatesCIK φ₁ φ₂)))
  /-- $\mathbf{Ax}_{\mathsf{C1}}$: $\mathbb{C}\varphi \to \varphi$. -/
  | axC1 (φ : Formula PropVar Agent) :
      RepairedAxiom ((Formula.commonIK φ).imp φ)
  /-- $\mathbf{Ax}_{\mathsf{C2}}$:
  $\mathbb{C}\varphi \to \mathbb{S}_i \mathbb{C}\varphi$. -/
  | axC2 (i : Agent) (φ : Formula PropVar Agent) :
      RepairedAxiom ((Formula.commonIK φ).imp (Formula.someTrueReason i (Formula.commonIK φ)))

/-- Original axiom schemas from `example.tex:628–683`, including the literal biconditional
$\mathbf{Ax}_{\mathsf{R}}: \mathbb{R}_i \varphi \leftrightarrow \mathbb{R}_i \mathbb{R}_i \varphi$
whose backward direction fails for switching tolerance $n_i \ge 1$. -/
inductive OriginalAxiom : Formula PropVar Agent → Prop
  /-- Literal $\mathbf{Ax}_{\mathsf{R}}$:
  $\mathbb{R}_i \varphi \leftrightarrow \mathbb{R}_i \mathbb{R}_i \varphi$. -/
  | axR (i : Agent) (φ : Formula PropVar Agent) :
      OriginalAxiom ((Formula.reason i φ).iff (Formula.reason i (Formula.reason i φ)))
  /-- $\mathbf{Ax}_{\mathsf{I1}}$: $\mathbb{I}_{i@\varphi} \varphi$. -/
  | axI1 (i : Agent) (φ : Formula PropVar Agent) :
      OriginalAxiom (Formula.indicates i φ φ)
  /-- $\mathbf{Ax}_{\mathsf{I2}}$:
  $\mathbb{I}_{i@\varphi_1} \mathbb{I}_{i@\varphi_1} \varphi_2 \to
  \mathbb{I}_{i@\varphi_1} \varphi_2$. -/
  | axI2 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      OriginalAxiom
        ((Formula.indicates i φ₁ (Formula.indicates i φ₁ φ₂)).imp (Formula.indicates i φ₁ φ₂))
  /-- $\mathbf{Ax}_{\mathsf{I3}}$:
  $\mathbb{I}_{i@(\mathbb{R}_i \varphi_1)} \varphi_2 \to \mathbb{I}_{i@\varphi_1} \varphi_2$. -/
  | axI3 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      OriginalAxiom
        ((Formula.indicates i (Formula.reason i φ₁) φ₂).imp (Formula.indicates i φ₁ φ₂))
  /-- $\mathbf{Ax}_{\mathsf{I4}}$:
  $\mathbb{I}_{i@\varphi_1} \varphi_2 \to
  \mathbb{I}_{i@\varphi_1} \mathbb{R}_i(\varphi_1 \land \varphi_2)$. -/
  | axI4 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      OriginalAxiom
        ((Formula.indicates i φ₁ φ₂).imp
          (Formula.indicates i φ₁ (Formula.reason i (φ₁.and φ₂))))
  /-- $\mathbf{Ax}_{\mathsf{I5}}$:
  $(\mathbb{I}_{i@\varphi_1} \varphi_2 \land \mathbb{I}_{i@(\varphi_1 \land \varphi_2)}
  \varphi_3) \to \mathbb{I}_{i@\varphi_1} \varphi_3$. -/
  | axI5 (i : Agent) (φ₁ φ₂ φ₃ : Formula PropVar Agent) :
      OriginalAxiom
        (((Formula.indicates i φ₁ φ₂).and (Formula.indicates i (φ₁.and φ₂) φ₃)).imp
          (Formula.indicates i φ₁ φ₃))
  /-- $\mathbf{Ax}_{\mathsf{I6}}$:
  $(\mathbb{I}_{i@\varphi_1} \varphi_2 \land \mathbb{I}_{i@\varphi_1}(\varphi_2 \to \varphi_3))
  \to \mathbb{I}_{i@\varphi_1} \varphi_3$. -/
  | axI6 (i : Agent) (φ₁ φ₂ φ₃ : Formula PropVar Agent) :
      OriginalAxiom
        (((Formula.indicates i φ₁ φ₂).and (Formula.indicates i φ₁ (φ₂.imp φ₃))).imp
          (Formula.indicates i φ₁ φ₃))
  /-- $\mathbf{Ax}_{\mathsf{B1}}$:
  $\mathbb{B}_{i@\varphi_1} \varphi_2 \leftrightarrow
  (\mathbb{R}_i \varphi_1 \land \mathbb{I}_{i@\varphi_1} \varphi_2)$. -/
  | axB1 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      OriginalAxiom
        ((Formula.hasReason i φ₁ φ₂).iff
          ((Formula.reason i φ₁).and (Formula.indicates i φ₁ φ₂)))
  /-- $\mathbf{Ax}_{\mathsf{B2}}$:
  $\mathbb{B}_{i@\varphi_1} \varphi_2 \to \mathbb{R}_i(\varphi_1 \land \varphi_2)$. -/
  | axB2 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      OriginalAxiom ((Formula.hasReason i φ₁ φ₂).imp (Formula.reason i (φ₁.and φ₂)))
  /-- $\mathbf{Ax}_{\mathsf{S1}}$:
  $(\varphi_1 \land \mathbb{B}_{i@\varphi_1} \varphi_2) \to \mathbb{S}_i \varphi_2$. -/
  | axS1 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      OriginalAxiom ((φ₁.and (Formula.hasReason i φ₁ φ₂)).imp (Formula.someTrueReason i φ₂))
  /-- $\mathbf{Ax}_{\mathsf{S2}}$: $\mathbb{S}_i \varphi \to \varphi$. -/
  | axS2 (i : Agent) (φ : Formula PropVar Agent) :
      OriginalAxiom ((Formula.someTrueReason i φ).imp φ)
  /-- $\mathbf{Ax}_{\mathsf{S3}}$:
  $\mathbb{S}_i \varphi \leftrightarrow \mathbb{S}_i \mathbb{S}_i \varphi$. -/
  | axS3 (i : Agent) (φ : Formula PropVar Agent) :
      OriginalAxiom
        ((Formula.someTrueReason i φ).iff (Formula.someTrueReason i (Formula.someTrueReason i φ)))
  /-- $\mathbf{Ax}_{\mathsf{S4}}$:
  $(\mathbb{S}_i \varphi_1 \land \mathbb{S}_i \varphi_2) \leftrightarrow
  \mathbb{S}_i(\varphi_1 \land \varphi_2)$. -/
  | axS4 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      OriginalAxiom
        (((Formula.someTrueReason i φ₁).and (Formula.someTrueReason i φ₂)).iff
          (Formula.someTrueReason i (φ₁.and φ₂)))
  /-- $\mathbf{Ax}_{\mathsf{G1}}$:
  $\mathbb{G}_{\varphi_1} \varphi_2 \to \mathbb{B}_{i@\varphi_1} \varphi_2$. -/
  | axG1 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      OriginalAxiom ((Formula.generatesCIK φ₁ φ₂).imp (Formula.hasReason i φ₁ φ₂))
  /-- $\mathbf{Ax}_{\mathsf{G2}}$:
  $\mathbb{G}_{\varphi_1} \varphi_2 \to
  \mathbb{B}_{i@\varphi_1} \mathbb{G}_{\varphi_1} \varphi_2$. -/
  | axG2 (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
      OriginalAxiom
        ((Formula.generatesCIK φ₁ φ₂).imp
          (Formula.hasReason i φ₁ (Formula.generatesCIK φ₁ φ₂)))
  /-- $\mathbf{Ax}_{\mathsf{C1}}$: $\mathbb{C}\varphi \to \varphi$. -/
  | axC1 (φ : Formula PropVar Agent) :
      OriginalAxiom ((Formula.commonIK φ).imp φ)
  /-- $\mathbf{Ax}_{\mathsf{C2}}$:
  $\mathbb{C}\varphi \to \mathbb{S}_i \mathbb{C}\varphi$. -/
  | axC2 (i : Agent) (φ : Formula PropVar Agent) :
      OriginalAxiom ((Formula.commonIK φ).imp (Formula.someTrueReason i (Formula.commonIK φ)))

/-! ### Deductive Systems (`example.tex:628, 684–686`) -/

/-- The original Hilbert-style proof system of Section 5 (`example.tex:628–686`), closing
propositional tautologies and `OriginalAxiom` schemas under modus ponens,
$\mathbf{R}_{\mathsf{R}}$, $\mathbf{R}_{\mathsf{I}}$, $\mathbf{R}_{\mathsf{G}}$, and
$\mathbf{R}_{\mathsf{C}}$. -/
inductive OriginalDerives : Formula PropVar Agent → Prop
  /-- Any classical propositional tautology is derivable. -/
  | propTaut {φ : Formula PropVar Agent} :
      φ.IsPropTautology → OriginalDerives φ
  /-- Any instance of `OriginalAxiom` is derivable. -/
  | ax {φ : Formula PropVar Agent} :
      OriginalAxiom φ → OriginalDerives φ
  /-- Modus ponens. -/
  | mp {φ ψ : Formula PropVar Agent} :
      OriginalDerives (φ.imp ψ) → OriginalDerives φ → OriginalDerives ψ
  /-- Rule $\mathbf{R}_{\mathsf{R}}$: from $\varphi$ derive $\mathbb{R}_i \varphi$. -/
  | rR (i : Agent) {φ : Formula PropVar Agent} :
      OriginalDerives φ → OriginalDerives (.reason i φ)
  /-- Rule $\mathbf{R}_{\mathsf{I}}$: from $\varphi_2$ derive
  $\mathbb{I}_{i@\varphi_1} \varphi_2$. -/
  | rI (i : Agent) (φ₁ : Formula PropVar Agent) {φ₂ : Formula PropVar Agent} :
      OriginalDerives φ₂ → OriginalDerives (.indicates i φ₁ φ₂)
  /-- Rule $\mathbf{R}_{\mathsf{G}}$: coinductive fixed-point introduction for
  $\mathbb{G}_{\varphi_1} \varphi_2$ using any covering list `agents` of all agents. -/
  | rG (agents : List Agent) (hcov : ∀ i : Agent, i ∈ agents)
      {φ₁ φ₂ φ₃ : Formula PropVar Agent} :
      OriginalDerives (φ₃.imp (Formula.conjAgents agents (fun i ↦ .hasReason i φ₁ φ₃))) →
      OriginalDerives (φ₃.imp (Formula.conjAgents agents (fun i ↦ .hasReason i φ₁ φ₂))) →
      OriginalDerives (φ₃.imp (.generatesCIK φ₁ φ₂))
  /-- Rule $\mathbf{R}_{\mathsf{C}}$: coinductive fixed-point introduction for
  $\mathbb{C}\varphi_2$ using any covering list `agents` of all agents. -/
  | rC (agents : List Agent) (hcov : ∀ i : Agent, i ∈ agents)
      {φ₁ φ₂ : Formula PropVar Agent} :
      OriginalDerives
        (φ₁.imp (Formula.conjAgents agents (fun i ↦ .someTrueReason i φ₁))) →
      OriginalDerives (φ₁.imp φ₂) →
      OriginalDerives (φ₁.imp (.commonIK φ₂))

/-- The repaired Hilbert-style proof system using `RepairedAxiom` (with one-way
$\mathbf{Ax}_{\mathsf{R}}^{\to}$). -/
inductive RepairedDerives : Formula PropVar Agent → Prop
  /-- Any classical propositional tautology is derivable. -/
  | propTaut {φ : Formula PropVar Agent} :
      φ.IsPropTautology → RepairedDerives φ
  /-- Any instance of `RepairedAxiom` is derivable. -/
  | ax {φ : Formula PropVar Agent} :
      RepairedAxiom φ → RepairedDerives φ
  /-- Modus ponens. -/
  | mp {φ ψ : Formula PropVar Agent} :
      RepairedDerives (φ.imp ψ) → RepairedDerives φ → RepairedDerives ψ
  /-- Rule $\mathbf{R}_{\mathsf{R}}$: from $\varphi$ derive $\mathbb{R}_i \varphi$. -/
  | rR (i : Agent) {φ : Formula PropVar Agent} :
      RepairedDerives φ → RepairedDerives (.reason i φ)
  /-- Rule $\mathbf{R}_{\mathsf{I}}$: from $\varphi_2$ derive
  $\mathbb{I}_{i@\varphi_1} \varphi_2$. -/
  | rI (i : Agent) (φ₁ : Formula PropVar Agent) {φ₂ : Formula PropVar Agent} :
      RepairedDerives φ₂ → RepairedDerives (.indicates i φ₁ φ₂)
  /-- Rule $\mathbf{R}_{\mathsf{G}}$: coinductive fixed-point introduction for
  $\mathbb{G}_{\varphi_1} \varphi_2$ using any covering list `agents` of all agents. -/
  | rG (agents : List Agent) (hcov : ∀ i : Agent, i ∈ agents)
      {φ₁ φ₂ φ₃ : Formula PropVar Agent} :
      RepairedDerives (φ₃.imp (Formula.conjAgents agents (fun i ↦ .hasReason i φ₁ φ₃))) →
      RepairedDerives (φ₃.imp (Formula.conjAgents agents (fun i ↦ .hasReason i φ₁ φ₂))) →
      RepairedDerives (φ₃.imp (.generatesCIK φ₁ φ₂))
  /-- Rule $\mathbf{R}_{\mathsf{C}}$: coinductive fixed-point introduction for
  $\mathbb{C}\varphi_2$ using any covering list `agents` of all agents. -/
  | rC (agents : List Agent) (hcov : ∀ i : Agent, i ∈ agents)
      {φ₁ φ₂ : Formula PropVar Agent} :
      RepairedDerives
        (φ₁.imp (Formula.conjAgents agents (fun i ↦ .someTrueReason i φ₁))) →
      RepairedDerives (φ₁.imp φ₂) →
      RepairedDerives (φ₁.imp (.commonIK φ₂))

private lemma repairedAxiom_originalDerives {φ : Formula PropVar Agent}
    (ha : RepairedAxiom φ) : OriginalDerives φ := by
  cases ha with
  | axRImp i ψ =>
    refine OriginalDerives.mp (OriginalDerives.propTaut ?_) (.ax (.axR i ψ))
    intro val
    simp only [Formula.propEval_imp, Formula.propEval_iff]
    exact fun h ↦ h.mp
  | axI1 i ψ => exact .ax (.axI1 i ψ)
  | axI2 i ψ₁ ψ₂ => exact .ax (.axI2 i ψ₁ ψ₂)
  | axI3 i ψ₁ ψ₂ => exact .ax (.axI3 i ψ₁ ψ₂)
  | axI4 i ψ₁ ψ₂ => exact .ax (.axI4 i ψ₁ ψ₂)
  | axI5 i ψ₁ ψ₂ ψ₃ => exact .ax (.axI5 i ψ₁ ψ₂ ψ₃)
  | axI6 i ψ₁ ψ₂ ψ₃ => exact .ax (.axI6 i ψ₁ ψ₂ ψ₃)
  | axB1 i ψ₁ ψ₂ => exact .ax (.axB1 i ψ₁ ψ₂)
  | axB2 i ψ₁ ψ₂ => exact .ax (.axB2 i ψ₁ ψ₂)
  | axS1 i ψ₁ ψ₂ => exact .ax (.axS1 i ψ₁ ψ₂)
  | axS2 i ψ => exact .ax (.axS2 i ψ)
  | axS3 i ψ => exact .ax (.axS3 i ψ)
  | axS4 i ψ₁ ψ₂ => exact .ax (.axS4 i ψ₁ ψ₂)
  | axG1 i ψ₁ ψ₂ => exact .ax (.axG1 i ψ₁ ψ₂)
  | axG2 i ψ₁ ψ₂ => exact .ax (.axG2 i ψ₁ ψ₂)
  | axC1 ψ => exact .ax (.axC1 ψ)
  | axC2 i ψ => exact .ax (.axC2 i ψ)

/-- Every formula derivable in the repaired system is derivable in the original system. -/
theorem repairedDerives_le_originalDerives {φ : Formula PropVar Agent}
    (h : RepairedDerives φ) : OriginalDerives φ := by
  induction h with
  | propTaut ht => exact .propTaut ht
  | ax ha => exact repairedAxiom_originalDerives ha
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | rR i _ ih => exact .rR i ih
  | rI i φ₁ _ ih => exact .rI i φ₁ ih
  | rG agents hcov _ _ ih₁ ih₂ => exact .rG agents hcov ih₁ ih₂
  | rC agents hcov _ _ ih₁ ih₂ => exact .rC agents hcov ih₁ ih₂

/-! ### Propositional Combinators and Section 2 Derived Rules (`example.tex:115–229`) -/

private lemma rep_comb₁ {α β : Formula PropVar Agent}
    (hα : RepairedDerives α)
    (ht : ∀ val : Formula PropVar Agent → Prop, (α.imp β).propEval val) :
    RepairedDerives β :=
  .mp (.propTaut ht) hα

private lemma rep_comb₂ {α β γ : Formula PropVar Agent}
    (hα : RepairedDerives α) (hβ : RepairedDerives β)
    (ht : ∀ val : Formula PropVar Agent → Prop, (α.imp (β.imp γ)).propEval val) :
    RepairedDerives γ :=
  .mp (.mp (.propTaut ht) hα) hβ

private lemma rep_comb₃ {α β γ δ : Formula PropVar Agent}
    (hα : RepairedDerives α) (hβ : RepairedDerives β) (hγ : RepairedDerives γ)
    (ht : ∀ val : Formula PropVar Agent → Prop, (α.imp (β.imp (γ.imp δ))).propEval val) :
    RepairedDerives δ :=
  .mp (.mp (.mp (.propTaut ht) hα) hβ) hγ

private lemma rep_imp_trans {φ ψ χ : Formula PropVar Agent}
    (h₁ : RepairedDerives (φ.imp ψ)) (h₂ : RepairedDerives (ψ.imp χ)) :
    RepairedDerives (φ.imp χ) :=
  rep_comb₂ h₁ h₂ (fun _ ↦ by simp; tauto)

private lemma rep_imp_and {χ φ ψ : Formula PropVar Agent}
    (h₁ : RepairedDerives (χ.imp φ)) (h₂ : RepairedDerives (χ.imp ψ)) :
    RepairedDerives (χ.imp (φ.and ψ)) :=
  rep_comb₂ h₁ h₂ (fun _ ↦ by simp; tauto)

private lemma rep_imp_conjList {χ : Formula PropVar Agent} :
    ∀ l : List (Formula PropVar Agent),
      (∀ φ ∈ l, RepairedDerives (χ.imp φ)) →
      RepairedDerives (χ.imp (Formula.conjList l))
  | [], _ => .propTaut (fun _ ↦ by simp)
  | φ :: tl, h =>
    rep_imp_and
      (h φ List.mem_cons_self)
      (rep_imp_conjList tl (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)))

private lemma rep_imp_conjAgents {χ : Formula PropVar Agent} (agents : List Agent)
    (f : Agent → Formula PropVar Agent)
    (h : ∀ i : Agent, RepairedDerives (χ.imp (f i))) :
    RepairedDerives (χ.imp (Formula.conjAgents agents f)) := by
  rw [Formula.conjAgents_apply]
  refine rep_imp_conjList (agents.map f) (fun φ hφ ↦ ?_)
  rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩
  exact h i

/-- Derived rule (`example.tex:115–122`):
$\mathbb{B}_{i@\varphi} \varphi \leftrightarrow \mathbb{R}_i \varphi$. -/
theorem derived_hasReason_self_iff_reason (i : Agent) (φ : Formula PropVar Agent) :
    RepairedDerives ((Formula.hasReason i φ φ).iff (Formula.reason i φ)) :=
  rep_comb₂ (.ax (.axB1 i φ φ)) (.ax (.axI1 i φ)) (fun _ ↦ by simp; tauto)

/-- Derived rule (`example.tex:127–132`):
$(\mathbb{B}_{i@\varphi_1} \varphi_2 \land \mathbb{B}_{i@\varphi_1}(\varphi_2 \to \varphi_3))
\to \mathbb{B}_{i@\varphi_1} \varphi_3$. -/
theorem derived_hasReason_mp (i : Agent) (φ₁ φ₂ φ₃ : Formula PropVar Agent) :
    RepairedDerives
      (((Formula.hasReason i φ₁ φ₂).and (Formula.hasReason i φ₁ (φ₂.imp φ₃))).imp
        (Formula.hasReason i φ₁ φ₃)) := by
  have hStep :
      RepairedDerives
        (((Formula.hasReason i φ₁ φ₂).and (Formula.hasReason i φ₁ (φ₂.imp φ₃))).imp
          ((Formula.reason i φ₁).and (Formula.indicates i φ₁ φ₃))) :=
    rep_comb₃
      (.ax (.axB1 i φ₁ φ₂))
      (.ax (.axB1 i φ₁ (φ₂.imp φ₃)))
      (.ax (.axI6 i φ₁ φ₂ φ₃))
      (fun _ ↦ by simp; tauto)
  exact rep_comb₂ hStep (.ax (.axB1 i φ₁ φ₃)) (fun _ ↦ by simp; tauto)

/-- Derived rule (`example.tex:135`):
$(\mathbb{I}_{i@\varphi_1} \varphi_2 \land \mathbb{I}_{i@\varphi_1} \varphi_3) \to
\mathbb{I}_{i@\varphi_1}(\varphi_2 \land \varphi_3)$. -/
theorem derived_indicates_and (i : Agent) (φ₁ φ₂ φ₃ : Formula PropVar Agent) :
    RepairedDerives
      (((Formula.indicates i φ₁ φ₂).and (Formula.indicates i φ₁ φ₃)).imp
        (Formula.indicates i φ₁ (φ₂.and φ₃))) := by
  have hcurried : RepairedDerives (φ₂.imp (φ₃.imp (φ₂.and φ₃))) :=
    .propTaut (fun _ ↦ by simp; tauto)
  have hIcurried :
      RepairedDerives (Formula.indicates i φ₁ (φ₂.imp (φ₃.imp (φ₂.and φ₃)))) :=
    .rI i φ₁ hcurried
  have h1 :
      RepairedDerives
        ((Formula.indicates i φ₁ φ₂).imp
          (Formula.indicates i φ₁ (φ₃.imp (φ₂.and φ₃)))) :=
    rep_comb₂ (.ax (.axI6 i φ₁ φ₂ (φ₃.imp (φ₂.and φ₃)))) hIcurried
      (fun _ ↦ by simp; tauto)
  exact rep_comb₂ h1 (.ax (.axI6 i φ₁ φ₃ (φ₂.and φ₃))) (fun _ ↦ by simp; tauto)

/-- Derived rule (`example.tex:137–142`):
$(\mathbb{B}_{i@\varphi_1} \varphi_2 \land \mathbb{B}_{i@\varphi_1} \varphi_3) \to
\mathbb{B}_{i@\varphi_1}(\varphi_2 \land \varphi_3)$. -/
theorem derived_hasReason_and (i : Agent) (φ₁ φ₂ φ₃ : Formula PropVar Agent) :
    RepairedDerives
      (((Formula.hasReason i φ₁ φ₂).and (Formula.hasReason i φ₁ φ₃)).imp
        (Formula.hasReason i φ₁ (φ₂.and φ₃))) := by
  have hStep :
      RepairedDerives
        (((Formula.hasReason i φ₁ φ₂).and (Formula.hasReason i φ₁ φ₃)).imp
          ((Formula.reason i φ₁).and (Formula.indicates i φ₁ (φ₂.and φ₃)))) :=
    rep_comb₃
      (.ax (.axB1 i φ₁ φ₂))
      (.ax (.axB1 i φ₁ φ₃))
      (derived_indicates_and i φ₁ φ₂ φ₃)
      (fun _ ↦ by simp; tauto)
  exact rep_comb₂ hStep (.ax (.axB1 i φ₁ (φ₂.and φ₃))) (fun _ ↦ by simp; tauto)

/-- Derived rule (`example.tex:144`): from $\varphi_1 \to \varphi_2$ derive
$\mathbb{I}_{i@\varphi_1} \varphi_2$. -/
theorem derived_indicates_of_imp (i : Agent) {φ₁ φ₂ : Formula PropVar Agent}
    (h : RepairedDerives (φ₁.imp φ₂)) :
    RepairedDerives (Formula.indicates i φ₁ φ₂) :=
  rep_comb₃ (.ax (.axI1 i φ₁)) (.rI i φ₁ h) (.ax (.axI6 i φ₁ φ₁ φ₂))
    (fun _ ↦ by simp; tauto)

/-- Derived rule (`example.tex:146`): from $\varphi_2 \to \varphi_3$ derive
$\mathbb{I}_{i@\varphi_1} \varphi_2 \to \mathbb{I}_{i@\varphi_1} \varphi_3$. -/
theorem derived_indicates_mono (i : Agent) (φ₁ : Formula PropVar Agent)
    {φ₂ φ₃ : Formula PropVar Agent} (h : RepairedDerives (φ₂.imp φ₃)) :
    RepairedDerives ((Formula.indicates i φ₁ φ₂).imp (Formula.indicates i φ₁ φ₃)) :=
  rep_comb₂ (.rI i φ₁ h) (.ax (.axI6 i φ₁ φ₂ φ₃)) (fun _ ↦ by simp; tauto)

/-- Derived rule (`example.tex:148`): from $\varphi_2 \to \varphi_3$ derive
$\mathbb{B}_{i@\varphi_1} \varphi_2 \to \mathbb{B}_{i@\varphi_1} \varphi_3$. -/
theorem derived_hasReason_mono (i : Agent) (φ₁ : Formula PropVar Agent)
    {φ₂ φ₃ : Formula PropVar Agent} (h : RepairedDerives (φ₂.imp φ₃)) :
    RepairedDerives ((Formula.hasReason i φ₁ φ₂).imp (Formula.hasReason i φ₁ φ₃)) :=
  rep_comb₃
    (.ax (.axB1 i φ₁ φ₂))
    (derived_indicates_mono i φ₁ h)
    (.ax (.axB1 i φ₁ φ₃))
    (fun _ ↦ by simp; tauto)

/-- Derived reflection principle (Section 2, `example.tex:149–159`, from `Ax_B1` and `Ax_I2`):
$\mathbb{B}_{i@\varphi_1} \mathbb{B}_{i@\varphi_1} \varphi_2 \to
\mathbb{B}_{i@\varphi_1} \varphi_2$. -/
theorem derived_hasReason_reflect (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    RepairedDerives
      ((Formula.hasReason i φ₁ (Formula.hasReason i φ₁ φ₂)).imp
        (Formula.hasReason i φ₁ φ₂)) := by
  have hBI : RepairedDerives ((Formula.hasReason i φ₁ φ₂).imp (Formula.indicates i φ₁ φ₂)) :=
    rep_comb₁ (.ax (.axB1 i φ₁ φ₂)) (fun _ ↦ by simp; tauto)
  have hII :
      RepairedDerives
        ((Formula.indicates i φ₁ (Formula.hasReason i φ₁ φ₂)).imp
          (Formula.indicates i φ₁ (Formula.indicates i φ₁ φ₂))) :=
    derived_indicates_mono i φ₁ hBI
  have hInd :
      RepairedDerives
        ((Formula.indicates i φ₁ (Formula.hasReason i φ₁ φ₂)).imp
          (Formula.indicates i φ₁ φ₂)) :=
    rep_imp_trans hII (.ax (.axI2 i φ₁ φ₂))
  exact rep_comb₃
    (.ax (.axB1 i φ₁ (Formula.hasReason i φ₁ φ₂)))
    hInd
    (.ax (.axB1 i φ₁ φ₂))
    (fun _ ↦ by simp; tauto)

/-- Derived valid-reasoner rule (`example.tex:152–153`):
$(\varphi_1 \land \mathbb{B}_{i@\varphi_1} \varphi_2) \to \varphi_2$. -/
theorem derived_hasReason_sound (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    RepairedDerives ((φ₁.and (Formula.hasReason i φ₁ φ₂)).imp φ₂) :=
  rep_imp_trans (.ax (.axS1 i φ₁ φ₂)) (.ax (.axS2 i φ₂))

/-- Derived rule (Section 2, `example.tex:155–182`):
$\mathbb{I}_{i@\varphi_1} \varphi_2 \to
\mathbb{I}_{i@\varphi_1} \mathbb{S}_i \varphi_2$. -/
theorem derived_indicates_someTrueReason (i : Agent) (φ₁ φ₂ : Formula PropVar Agent) :
    RepairedDerives
      ((Formula.indicates i φ₁ φ₂).imp
        (Formula.indicates i φ₁ (Formula.someTrueReason i φ₂))) := by
  have hI1 : RepairedDerives (Formula.indicates i φ₁ φ₁) := .ax (.axI1 i φ₁)
  have hAnd :
      RepairedDerives
        ((Formula.indicates i φ₁ φ₂).imp (Formula.indicates i φ₁ (φ₁.and φ₂))) :=
    rep_comb₂ hI1 (derived_indicates_and i φ₁ φ₁ φ₂) (fun _ ↦ by simp; tauto)
  have hInd2 : RepairedDerives (Formula.indicates i (φ₁.and φ₂) φ₂) :=
    derived_indicates_of_imp i (.propTaut (fun _ ↦ by simp))
  have hIInd2 :
      RepairedDerives (Formula.indicates i φ₁ (Formula.indicates i (φ₁.and φ₂) φ₂)) :=
    .rI i φ₁ hInd2
  have hR :
      RepairedDerives
        ((Formula.indicates i φ₁ φ₂).imp
          (Formula.indicates i φ₁ (Formula.reason i (φ₁.and φ₂)))) :=
    .ax (.axI4 i φ₁ φ₂)
  have hRI1 :
      RepairedDerives
        ((Formula.indicates i φ₁ φ₂).imp
          ((Formula.indicates i φ₁ (Formula.reason i (φ₁.and φ₂))).and
            (Formula.indicates i φ₁ (Formula.indicates i (φ₁.and φ₂) φ₂)))) :=
    rep_comb₂ hR hIInd2 (fun _ ↦ by simp; tauto)
  have hRI :
      RepairedDerives
        ((Formula.indicates i φ₁ φ₂).imp
          (Formula.indicates i φ₁
            ((Formula.reason i (φ₁.and φ₂)).and (Formula.indicates i (φ₁.and φ₂) φ₂)))) :=
    rep_imp_trans hRI1
      (derived_indicates_and i φ₁
        (Formula.reason i (φ₁.and φ₂)) (Formula.indicates i (φ₁.and φ₂) φ₂))
  have hBmono :
      RepairedDerives
        ((Formula.indicates i φ₁
            ((Formula.reason i (φ₁.and φ₂)).and (Formula.indicates i (φ₁.and φ₂) φ₂))).imp
          (Formula.indicates i φ₁ (Formula.hasReason i (φ₁.and φ₂) φ₂))) :=
    derived_indicates_mono i φ₁
      (rep_comb₁ (.ax (.axB1 i (φ₁.and φ₂) φ₂)) (fun _ ↦ by simp; tauto))
  have hB :
      RepairedDerives
        ((Formula.indicates i φ₁ φ₂).imp
          (Formula.indicates i φ₁ (Formula.hasReason i (φ₁.and φ₂) φ₂))) :=
    rep_imp_trans hRI hBmono
  have hConj :
      RepairedDerives
        ((Formula.indicates i φ₁ φ₂).imp
          (Formula.indicates i φ₁
            ((φ₁.and φ₂).and (Formula.hasReason i (φ₁.and φ₂) φ₂)))) :=
    rep_imp_trans
      (rep_imp_and hAnd hB)
      (derived_indicates_and i φ₁ (φ₁.and φ₂) (Formula.hasReason i (φ₁.and φ₂) φ₂))
  exact rep_imp_trans hConj (derived_indicates_mono i φ₁ (.ax (.axS1 i (φ₁.and φ₂) φ₂)))

/-- Derived rule (`example.tex:223–229`): if at least one agent exists and `agents` covers all
agents, then $(\varphi_1 \land \mathbb{G}_{\varphi_1} \varphi_2) \to \mathbb{C}\varphi_2$. -/
theorem derived_commonIK_of_generatesCIK [Nonempty Agent] (agents : List Agent)
    (hcov : ∀ i : Agent, i ∈ agents) (φ₁ φ₂ : Formula PropVar Agent) :
    RepairedDerives ((φ₁.and (Formula.generatesCIK φ₁ φ₂)).imp (Formula.commonIK φ₂)) := by
  let χ : Formula PropVar Agent := φ₁.and (.generatesCIK φ₁ φ₂)
  have hPointwise : ∀ i : Agent, RepairedDerives (χ.imp (.someTrueReason i χ)) := by
    intro i
    have hGR : RepairedDerives ((Formula.generatesCIK φ₁ φ₂).imp (Formula.reason i φ₁)) :=
      rep_comb₂ (.ax (.axG1 i φ₁ φ₂)) (.ax (.axB1 i φ₁ φ₂)) (fun _ ↦ by simp; tauto)
    have hBself :
        RepairedDerives ((Formula.generatesCIK φ₁ φ₂).imp (Formula.hasReason i φ₁ φ₁)) :=
      rep_comb₃ hGR (.ax (.axI1 i φ₁)) (.ax (.axB1 i φ₁ φ₁)) (fun _ ↦ by simp; tauto)
    have hBchi :
        RepairedDerives ((Formula.generatesCIK φ₁ φ₂).imp (Formula.hasReason i φ₁ χ)) :=
      rep_imp_trans
        (rep_imp_and hBself (.ax (.axG2 i φ₁ φ₂)))
        (derived_hasReason_and i φ₁ φ₁ (.generatesCIK φ₁ φ₂))
    have hS :
        RepairedDerives
          ((φ₁.and (Formula.generatesCIK φ₁ φ₂)).imp (Formula.someTrueReason i χ)) :=
      rep_comb₂ hBchi (.ax (.axS1 i φ₁ χ)) (fun _ ↦ by simp [χ]; tauto)
    exact hS
  have hEvery :
      RepairedDerives (χ.imp (Formula.conjAgents agents (fun i ↦ .someTrueReason i χ))) :=
    rep_imp_conjAgents agents (fun i ↦ .someTrueReason i χ) hPointwise
  obtain ⟨i₀⟩ := ‹Nonempty Agent›
  have hConcl : RepairedDerives (χ.imp φ₂) :=
    rep_comb₂ (.ax (.axG1 i₀ φ₁ φ₂)) (derived_hasReason_sound i₀ φ₁ φ₂)
      (fun _ ↦ by simp [χ]; tauto)
  exact .rC agents hcov hEvery hConcl

/-! ### Non-Vacuity Check -/

/-- Non-vacuity check: in a two-agent, two-variable instance, a non-tautological common
inductive knowledge formula is derivable in both `RepairedDerives` and `OriginalDerives`. -/
theorem repaired_example_derivable :
    ∃ φ : Formula (Fin 2) (Fin 2),
      RepairedDerives φ ∧ OriginalDerives φ ∧ ¬ φ.IsPropTautology := by
  let agents : List (Fin 2) := [0, 1]
  have hcov : ∀ i : Fin 2, i ∈ agents := by decide
  let φ₂ : Formula (Fin 2) (Fin 2) := (Formula.var 0).imp (Formula.var 0)
  let φ : Formula (Fin 2) (Fin 2) := Formula.commonIK φ₂
  have htop : RepairedDerives (Formula.top : Formula (Fin 2) (Fin 2)) :=
    .propTaut (fun _ ↦ by simp)
  have hφ₂ : RepairedDerives φ₂ := .propTaut (fun _ ↦ by simp [φ₂])
  have hGtop : ∀ i : Fin 2, RepairedDerives (Formula.top.imp (.hasReason i .top .top)) :=
    fun i ↦
      rep_comb₃ (.rR i htop) (.ax (.axI1 i .top)) (.ax (.axB1 i .top .top))
        (fun _ ↦ by simp; tauto)
  have hGφ₂ : ∀ i : Fin 2, RepairedDerives (Formula.top.imp (.hasReason i .top φ₂)) :=
    fun i ↦
      rep_comb₃ (.rR i htop) (.rI i .top hφ₂) (.ax (.axB1 i .top φ₂))
        (fun _ ↦ by simp; tauto)
  have hGenImp : RepairedDerives (Formula.top.imp (.generatesCIK .top φ₂)) :=
    .rG agents hcov
      (rep_imp_conjAgents agents _ hGtop)
      (rep_imp_conjAgents agents _ hGφ₂)
  have hGen : RepairedDerives (Formula.generatesCIK .top φ₂) := .mp hGenImp htop
  have hCIKImp : RepairedDerives ((Formula.top.and (.generatesCIK .top φ₂)).imp φ) :=
    derived_commonIK_of_generatesCIK agents hcov .top φ₂
  have hRep : RepairedDerives φ :=
    .mp hCIKImp (rep_comb₂ htop hGen (fun _ ↦ by simp))
  have hOrig : OriginalDerives φ := repairedDerives_le_originalDerives hRep
  have hNotTaut : ¬ φ.IsPropTautology := by
    intro ht
    exact ht (fun _ ↦ False)
  exact ⟨φ, hRep, hOrig, hNotTaut⟩

end Papers.arxiv_2602_06927
