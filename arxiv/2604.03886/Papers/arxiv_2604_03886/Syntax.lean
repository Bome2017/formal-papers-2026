module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Amorim, Paul Gazzillo, Max Taylor,
   Lance Joneckis, "From High-Level Types to Low-Level Monitors: Synthesizing Verified Runtime
   Checkers for MAVLink", arXiv:2604.03886, https://arxiv.org/abs/2604.03886. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Ext

/-!
# Platum Global RMPST Syntax, Refinement Logic, and IR Graphs

Formalizes the core syntax and data structures of Platum (`arXiv:2604.03886`, Sections 3.1--3.3
and 4.1):
- Base payload types (`BaseType`) and MAVLink tuple representations (`main.tex:373`);
- Quantifier-free arithmetic and boolean refinement expressions (`ArithExpr`, `RefProp`) with
  valuation semantics and substitution (`main.tex:364`);
- Inductive global Refined Multiparty Session Types (`GlobalType`, `ChoiceBranch`) isolating the
  five semantic components: sender, receiver, label, payload variables, and refinement predicate
  (`main.tex:353-360`);
- The finite directed Intermediate Representation graph (`IRGraph`, `IRState`, `IRTransition`)
  targeted by Platum's extraction and well-formedness checking passes (`main.tex:412-474`).

## Main definitions

- `ArithExpr`, `RefProp`, `evalArith`, `evalRefProp`: arithmetic and boolean refinement ASTs
  with denotational evaluation over integer variable environments `Env`.
- `GlobalType`, `ChoiceBranch`: global RMPST syntax with `end_`, `choice`, `mu`, and `recur`.
- `IRGraph`, `IRState`, `IRTransition`, `IRGraph.EpsStep`: intermediate representation graph for
  algorithmic well-formedness checking and monitor synthesis.

## Main results

- `evalArith_subst`, `evalRefProp_subst`: substitution commutes with refinement evaluation.
- `IRGraph.findState_eq_some_of_mem`: lookup determinism under unique state identifiers.
-/

public section

namespace Papers.arxiv_2604_03886

/-- Participant identifier in the set of protocol roles (`0` = GCS, `1` = UAV in Listing 2). -/
abbrev Participant : Type := ℕ

/-- Message label in the set of protocol labels (`main.tex:354`, Listing 3). -/
abbrev Label : Type := String

/-- Recursion binder identifier `X` in `μ X(v : τ). G` and `recur X(e)` (`main.tex:358-359`). -/
abbrev RecVar : Type := ℕ

/-- Node identifier in the Intermediate Representation graph `P` (`main.tex:472`). -/
abbrev StateId : Type := ℕ

/-- Valuation mapping payload and monitor-context variable names to integer values. -/
abbrev Env : Type := String → ℤ

/-- Reserved transition label marking internal recursion edges (`main.tex:434, 441`). -/
abbrev recurLabel : Label := "RECUR"

/-- Base (unrefined) payload types used in Platum and MAVLink XML transpilation
(`main.tex:354, 373, 507`). -/
inductive BaseType : Type where
  /-- Signed integer type (`int` / `int32_t`). -/
  | int : BaseType
  /-- Boolean type (`bool`). -/
  | bool : BaseType
  /-- Unsigned 8-bit integer (`u8`). -/
  | uint8 : BaseType
  /-- Unsigned 16-bit integer (`u16`). -/
  | uint16 : BaseType
  /-- Unsigned 32-bit integer (`u32`). -/
  | uint32 : BaseType
  /-- MAVLink enumeration type (`mav_type`). -/
  | mavType : BaseType
  /-- Named protocol message payload type (e.g., `mission_request_int`). -/
  | named (name : String) : BaseType
  /-- Product tuple of base field types (`main.tex:373`). -/
  | tuple (fields : List BaseType) : BaseType
  deriving Repr

/-- Binary arithmetic operators in Platum refinement expressions (`main.tex:364`). -/
inductive ArithOp : Type where
  /-- Addition (`+`). -/
  | add : ArithOp
  /-- Subtraction (`-`). -/
  | sub : ArithOp
  /-- Multiplication (`*`). -/
  | mul : ArithOp
  /-- Truncating integer division (`/`). -/
  | div : ArithOp
  deriving DecidableEq, Repr

/-- Arithmetic expressions appearing inside refinement predicates and loop updates
(`main.tex:364`). -/
inductive ArithExpr : Type where
  /-- Integer literal constant. -/
  | const (val : ℤ) : ArithExpr
  /-- Named payload or context variable. -/
  | var (name : String) : ArithExpr
  /-- Binary arithmetic application. -/
  | binOp (op : ArithOp) (lhs rhs : ArithExpr) : ArithExpr
  deriving DecidableEq, Repr

/-- Relational comparison operators in Platum refinement predicates (`main.tex:364`, Fig. 3). -/
inductive RelOp : Type where
  /-- Equality (`=`, translated to `==`). -/
  | eq : RelOp
  /-- Inequality (`≠`, translated to `!=`). -/
  | ne : RelOp
  /-- Strict less-than (`<`). -/
  | lt : RelOp
  /-- Less-than-or-equal (`≤`, translated to `<=`). -/
  | le : RelOp
  /-- Strict greater-than (`>`). -/
  | gt : RelOp
  /-- Greater-than-or-equal (`≥`, translated to `>=`). -/
  | ge : RelOp
  deriving DecidableEq, Repr

/-- Decidable boolean refinement formulas constraining payload and context values
(`main.tex:364, 498, 527-534`). -/
inductive RefProp : Type where
  /-- Boolean constant (`true` or `false`). -/
  | boolConst (val : Bool) : RefProp
  /-- Relational comparison between two arithmetic expressions. -/
  | rel (op : RelOp) (lhs rhs : ArithExpr) : RefProp
  /-- Boolean negation (`¬`). -/
  | not (arg : RefProp) : RefProp
  /-- Boolean conjunction (`∧`). -/
  | and (lhs rhs : RefProp) : RefProp
  /-- Boolean disjunction (`∨`). -/
  | or (lhs rhs : RefProp) : RefProp
  deriving DecidableEq, Repr

/-- Update an integer environment `ρ` at variable `x` with value `v`. -/
def updateEnv (ρ : Env) (x : String) (v : ℤ) : Env :=
  fun y ↦ if y = x then v else ρ y

/-- Evaluating `updateEnv` at the updated key returns the new value. -/
@[simp]
theorem updateEnv_same (ρ : Env) (x : String) (v : ℤ) :
    updateEnv ρ x v x = v := by
  simp [updateEnv]

/-- Evaluating `updateEnv` at a distinct key returns the previous value. -/
@[simp]
theorem updateEnv_ne (ρ : Env) {x y : String} (h : y ≠ x) (v : ℤ) :
    updateEnv ρ x v y = ρ y := by
  simp [updateEnv, h]

/-- Evaluation of a binary arithmetic operator on integers.
Division uses truncating integer division `Int.tdiv` (matching C signed division; totalized to
`0` at divisor `0`). -/
def evalArithOp : ArithOp → ℤ → ℤ → ℤ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => Int.tdiv a b

@[simp] theorem evalArithOp_add (a b : ℤ) : evalArithOp .add a b = a + b := by rfl
@[simp] theorem evalArithOp_sub (a b : ℤ) : evalArithOp .sub a b = a - b := by rfl
@[simp] theorem evalArithOp_mul (a b : ℤ) : evalArithOp .mul a b = a * b := by rfl
@[simp] theorem evalArithOp_div (a b : ℤ) : evalArithOp .div a b = Int.tdiv a b := by rfl

/-- Evaluate an arithmetic expression `e` under environment `ρ`. -/
def evalArith (ρ : Env) : ArithExpr → ℤ
  | .const n => n
  | .var x => ρ x
  | .binOp op l r => evalArithOp op (evalArith ρ l) (evalArith ρ r)

@[simp] theorem evalArith_const (ρ : Env) (n : ℤ) : evalArith ρ (.const n) = n := by rfl
@[simp] theorem evalArith_var (ρ : Env) (x : String) : evalArith ρ (.var x) = ρ x := by rfl
@[simp] theorem evalArith_binOp (ρ : Env) (op : ArithOp) (l r : ArithExpr) :
    evalArith ρ (.binOp op l r) = evalArithOp op (evalArith ρ l) (evalArith ρ r) := by rfl

/-- Evaluation of a relational comparison operator on integers. -/
def evalRelOp : RelOp → ℤ → ℤ → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

@[simp] theorem evalRelOp_eq (a b : ℤ) : evalRelOp .eq a b = decide (a = b) := by rfl
@[simp] theorem evalRelOp_ne (a b : ℤ) : evalRelOp .ne a b = decide (a ≠ b) := by rfl
@[simp] theorem evalRelOp_lt (a b : ℤ) : evalRelOp .lt a b = decide (a < b) := by rfl
@[simp] theorem evalRelOp_le (a b : ℤ) : evalRelOp .le a b = decide (a ≤ b) := by rfl
@[simp] theorem evalRelOp_gt (a b : ℤ) : evalRelOp .gt a b = decide (a > b) := by rfl
@[simp] theorem evalRelOp_ge (a b : ℤ) : evalRelOp .ge a b = decide (a ≥ b) := by rfl

/-- Evaluate a boolean refinement predicate `φ` under environment `ρ`. -/
def evalRefProp (ρ : Env) : RefProp → Bool
  | .boolConst b => b
  | .rel op l r => evalRelOp op (evalArith ρ l) (evalArith ρ r)
  | .not p => !evalRefProp ρ p
  | .and l r => evalRefProp ρ l && evalRefProp ρ r
  | .or l r => evalRefProp ρ l || evalRefProp ρ r

@[simp] theorem evalRefProp_boolConst (ρ : Env) (b : Bool) :
    evalRefProp ρ (.boolConst b) = b := by rfl
@[simp] theorem evalRefProp_rel (ρ : Env) (op : RelOp) (l r : ArithExpr) :
    evalRefProp ρ (.rel op l r) = evalRelOp op (evalArith ρ l) (evalArith ρ r) := by rfl
@[simp] theorem evalRefProp_not (ρ : Env) (p : RefProp) :
    evalRefProp ρ (.not p) = !evalRefProp ρ p := by rfl
@[simp] theorem evalRefProp_and (ρ : Env) (l r : RefProp) :
    evalRefProp ρ (.and l r) = (evalRefProp ρ l && evalRefProp ρ r) := by rfl
@[simp] theorem evalRefProp_or (ρ : Env) (l r : RefProp) :
    evalRefProp ρ (.or l r) = (evalRefProp ρ l || evalRefProp ρ r) := by rfl

/-- Apply a simultaneous list of context updates `(x, e)` by evaluating each `e` in `ρEval`
and storing the result in `ρBase`. -/
def applyUpdates (ρEval ρBase : Env) : List (String × ArithExpr) → Env
  | [] => ρBase
  | (x, e) :: rest => updateEnv (applyUpdates ρEval ρBase rest) x (evalArith ρEval e)

@[simp] theorem applyUpdates_nil (ρEval ρBase : Env) :
    applyUpdates ρEval ρBase [] = ρBase := by rfl

@[simp] theorem applyUpdates_cons (ρEval ρBase : Env) (x : String) (e : ArithExpr)
    (rest : List (String × ArithExpr)) :
    applyUpdates ρEval ρBase ((x, e) :: rest) =
      updateEnv (applyUpdates ρEval ρBase rest) x (evalArith ρEval e) := by rfl

/-- Substitute variable `x` with arithmetic expression `repl` inside an arithmetic expression. -/
def ArithExpr.subst : ArithExpr → String → ArithExpr → ArithExpr
  | .const n, _, _ => .const n
  | .var y, x, repl => if y = x then repl else .var y
  | .binOp op l r, x, repl => .binOp op (l.subst x repl) (r.subst x repl)

@[simp] theorem ArithExpr.subst_const (x : String) (repl : ArithExpr) (n : ℤ) :
    (ArithExpr.const n).subst x repl = .const n := by rfl

@[simp] theorem ArithExpr.subst_var (x : String) (repl : ArithExpr) (y : String) :
    (ArithExpr.var y).subst x repl = if y = x then repl else .var y := by rfl

@[simp] theorem ArithExpr.subst_binOp (x : String) (repl : ArithExpr) (op : ArithOp)
    (l r : ArithExpr) :
    (ArithExpr.binOp op l r).subst x repl = .binOp op (l.subst x repl) (r.subst x repl) := by rfl

/-- Substitution in an arithmetic expression commutes with evaluation. -/
theorem evalArith_subst (ρ : Env) (x : String) (repl e : ArithExpr) :
    evalArith ρ (e.subst x repl) = evalArith (updateEnv ρ x (evalArith ρ repl)) e := by
  induction e with
  | const n => simp
  | var y =>
    by_cases h : y = x
    · subst h
      simp
    · simp [h]
  | binOp op l r ihl ihr =>
    simp [ihl, ihr]

/-- Substitute variable `x` with arithmetic expression `repl` inside a refinement predicate. -/
def RefProp.subst : RefProp → String → ArithExpr → RefProp
  | .boolConst b, _, _ => .boolConst b
  | .rel op l r, x, repl => .rel op (l.subst x repl) (r.subst x repl)
  | .not p, x, repl => .not (p.subst x repl)
  | .and l r, x, repl => .and (l.subst x repl) (r.subst x repl)
  | .or l r, x, repl => .or (l.subst x repl) (r.subst x repl)

@[simp] theorem RefProp.subst_boolConst (x : String) (repl : ArithExpr) (b : Bool) :
    (RefProp.boolConst b).subst x repl = .boolConst b := by rfl

@[simp] theorem RefProp.subst_rel (x : String) (repl : ArithExpr) (op : RelOp)
    (l r : ArithExpr) :
    (RefProp.rel op l r).subst x repl = .rel op (l.subst x repl) (r.subst x repl) := by rfl

@[simp] theorem RefProp.subst_not (x : String) (repl : ArithExpr) (p : RefProp) :
    (RefProp.not p).subst x repl = .not (p.subst x repl) := by rfl

@[simp] theorem RefProp.subst_and (x : String) (repl : ArithExpr) (l r : RefProp) :
    (RefProp.and l r).subst x repl = .and (l.subst x repl) (r.subst x repl) := by rfl

@[simp] theorem RefProp.subst_or (x : String) (repl : ArithExpr) (l r : RefProp) :
    (RefProp.or l r).subst x repl = .or (l.subst x repl) (r.subst x repl) := by rfl

/-- Substitution in a refinement predicate commutes with evaluation. -/
theorem evalRefProp_subst (ρ : Env) (x : String) (repl : ArithExpr) (φ : RefProp) :
    evalRefProp ρ (φ.subst x repl) = evalRefProp (updateEnv ρ x (evalArith ρ repl)) φ := by
  induction φ with
  | boolConst b => simp
  | rel op l r => simp [evalArith_subst]
  | not p ih => simp [ih]
  | and l r ihl ihr => simp [ihl, ihr]
  | or l r ihl ihr => simp [ihl, ihr]

mutual

/-- Inductive syntax of Platum global Refined Multiparty Session Types (`main.tex:355-360`):
`G ::= end | p_i → p_j : { l_k(x_k : τ_k) → G_k }_{k ∈ K} | μ X(v : τ). G | recur X(e)`. -/
inductive GlobalType : Type where
  /-- Protocol termination (`end`, `main.tex:356`). -/
  | end_ : GlobalType
  /-- Directed multiparty choice interaction `sender → receiver : { branches }`
  (`main.tex:357`). -/
  | choice (sender receiver : Participant) (branches : List ChoiceBranch) : GlobalType
  /-- Parameterized recursion binder `μ recVar(binderVar : baseType { refinement })(initExpr). body`
  (`main.tex:284, 358, 389`). -/
  | mu (recVar : RecVar) (binderVar : String) (baseType : BaseType) (refinement : RefProp)
      (initExpr : ArithExpr) (body : GlobalType) : GlobalType
  /-- Recursive jump `recur recVar(argExpr)` (`main.tex:359, 395`). -/
  | recur (recVar : RecVar) (argExpr : ArithExpr) : GlobalType
  deriving Repr

/-- A single labeled branch inside a `GlobalType.choice` node carrying the message label,
payload variable names, base payload type, refinement predicate, and continuation
(`main.tex:357`). -/
inductive ChoiceBranch : Type where
  /-- Construct a choice branch from label, payload variables, base type, refinement, and
  continuation. -/
  | mk (label : Label) (payloadVars : List String) (baseType : BaseType)
      (refinement : RefProp) (cont : GlobalType) : ChoiceBranch
  deriving Repr

end

/-- Label of a choice branch. -/
def ChoiceBranch.label : ChoiceBranch → Label
  | .mk lbl _ _ _ _ => lbl

/-- Payload variable names bound by a choice branch. -/
def ChoiceBranch.payloadVars : ChoiceBranch → List String
  | .mk _ vars _ _ _ => vars

/-- Base payload type of a choice branch. -/
def ChoiceBranch.baseType : ChoiceBranch → BaseType
  | .mk _ _ ty _ _ => ty

/-- Refinement predicate of a choice branch. -/
def ChoiceBranch.refinement : ChoiceBranch → RefProp
  | .mk _ _ _ φ _ => φ

/-- Continuation session type of a choice branch. -/
def ChoiceBranch.cont : ChoiceBranch → GlobalType
  | .mk _ _ _ _ cont => cont

@[simp] theorem ChoiceBranch.label_mk (lbl : Label) (vars : List String) (ty : BaseType)
    (φ : RefProp) (cont : GlobalType) :
    (ChoiceBranch.mk lbl vars ty φ cont).label = lbl := by rfl

@[simp] theorem ChoiceBranch.payloadVars_mk (lbl : Label) (vars : List String) (ty : BaseType)
    (φ : RefProp) (cont : GlobalType) :
    (ChoiceBranch.mk lbl vars ty φ cont).payloadVars = vars := by rfl

@[simp] theorem ChoiceBranch.baseType_mk (lbl : Label) (vars : List String) (ty : BaseType)
    (φ : RefProp) (cont : GlobalType) :
    (ChoiceBranch.mk lbl vars ty φ cont).baseType = ty := by rfl

@[simp] theorem ChoiceBranch.refinement_mk (lbl : Label) (vars : List String) (ty : BaseType)
    (φ : RefProp) (cont : GlobalType) :
    (ChoiceBranch.mk lbl vars ty φ cont).refinement = φ := by rfl

@[simp] theorem ChoiceBranch.cont_mk (lbl : Label) (vars : List String) (ty : BaseType)
    (φ : RefProp) (cont : GlobalType) :
    (ChoiceBranch.mk lbl vars ty φ cont).cont = cont := by rfl

mutual

/-- Collect all message labels occurring in a global session type in preorder. -/
def GlobalType.allLabels : GlobalType → List Label
  | .end_ => []
  | .choice _ _ branches => GlobalType.allLabelsBranches branches
  | .mu _ _ _ _ _ body => body.allLabels
  | .recur _ _ => []

/-- Collect all message labels occurring across a list of choice branches. -/
def GlobalType.allLabelsBranches : List ChoiceBranch → List Label
  | [] => []
  | .mk lbl _ _ _ cont :: rest => lbl :: cont.allLabels ++ GlobalType.allLabelsBranches rest

end

/-- Collect all message labels appearing in a single choice branch (its head label and
continuation labels). -/
def ChoiceBranch.allLabels : ChoiceBranch → List Label
  | .mk lbl _ _ _ cont => lbl :: cont.allLabels

@[simp] theorem ChoiceBranch.allLabels_mk (lbl : Label) (vars : List String) (ty : BaseType)
    (φ : RefProp) (cont : GlobalType) :
    (ChoiceBranch.mk lbl vars ty φ cont).allLabels = lbl :: cont.allLabels := by rfl

@[simp] theorem GlobalType.allLabels_end : GlobalType.end_.allLabels = [] := by rfl
@[simp] theorem GlobalType.allLabels_choice (s r : Participant) (bs : List ChoiceBranch) :
    (GlobalType.choice s r bs).allLabels = GlobalType.allLabelsBranches bs := by rfl
@[simp] theorem GlobalType.allLabels_mu (X : RecVar) (v : String) (τ : BaseType)
    (φ : RefProp) (e₀ : ArithExpr) (body : GlobalType) :
    (GlobalType.mu X v τ φ e₀ body).allLabels = body.allLabels := by rfl
@[simp] theorem GlobalType.allLabels_recur (X : RecVar) (e : ArithExpr) :
    (GlobalType.recur X e).allLabels = [] := by rfl
@[simp] theorem GlobalType.allLabelsBranches_nil :
    GlobalType.allLabelsBranches [] = [] := by rfl
@[simp] theorem GlobalType.allLabelsBranches_cons (b : ChoiceBranch) (rest : List ChoiceBranch) :
    GlobalType.allLabelsBranches (b :: rest) =
      b.allLabels ++ GlobalType.allLabelsBranches rest := by
  cases b
  rfl

/-- `GlobalType.allLabelsBranches` equals `List.flatMap ChoiceBranch.allLabels`. -/
theorem GlobalType.allLabelsBranches_eq_flatMap (bs : List ChoiceBranch) :
    GlobalType.allLabelsBranches bs = bs.flatMap ChoiceBranch.allLabels := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp [ih]

mutual

/-- Scope-closedness of recursion variables: every `recur X` occurs under an enclosing `mu X`
recorded in `bound`. -/
def GlobalType.Closed (bound : List RecVar) : GlobalType → Prop
  | .end_ => True
  | .choice _ _ branches => GlobalType.ClosedBranches bound branches
  | .mu X _ _ _ _ body => body.Closed (X :: bound)
  | .recur X _ => X ∈ bound

/-- Scope-closedness lifted across a list of choice branches. -/
def GlobalType.ClosedBranches (bound : List RecVar) : List ChoiceBranch → Prop
  | [] => True
  | .mk _ _ _ _ cont :: rest =>
    cont.Closed bound ∧ GlobalType.ClosedBranches bound rest

end

@[simp] theorem GlobalType.closed_end (bound : List RecVar) :
    GlobalType.end_.Closed bound ↔ True := by rfl
@[simp] theorem GlobalType.closed_choice (bound : List RecVar) (s r : Participant)
    (bs : List ChoiceBranch) :
    (GlobalType.choice s r bs).Closed bound ↔ GlobalType.ClosedBranches bound bs := by rfl
@[simp] theorem GlobalType.closed_mu (bound : List RecVar) (X : RecVar) (v : String)
    (τ : BaseType) (φ : RefProp) (e₀ : ArithExpr) (body : GlobalType) :
    (GlobalType.mu X v τ φ e₀ body).Closed bound ↔ body.Closed (X :: bound) := by rfl
@[simp] theorem GlobalType.closed_recur (bound : List RecVar) (X : RecVar) (e : ArithExpr) :
    (GlobalType.recur X e).Closed bound ↔ X ∈ bound := by rfl
@[simp] theorem GlobalType.closedBranches_nil (bound : List RecVar) :
    GlobalType.ClosedBranches bound [] ↔ True := by rfl

/-- Characterization of `ClosedBranches` on a cons list. -/
theorem GlobalType.closedBranches_cons_iff (bound : List RecVar) (b : ChoiceBranch)
    (rest : List ChoiceBranch) :
    GlobalType.ClosedBranches bound (b :: rest) ↔
      b.cont.Closed bound ∧ GlobalType.ClosedBranches bound rest := by
  cases b
  rfl

mutual

/-- Every `choice` interaction in a global session type has at least one branch. -/
def GlobalType.NonEmptyChoices : GlobalType → Prop
  | .end_ => True
  | .choice _ _ branches => 0 < branches.length ∧ GlobalType.NonEmptyChoicesBranches branches
  | .mu _ _ _ _ _ body => body.NonEmptyChoices
  | .recur _ _ => True

/-- Non-empty choice condition lifted across a list of choice branches. -/
def GlobalType.NonEmptyChoicesBranches : List ChoiceBranch → Prop
  | [] => True
  | .mk _ _ _ _ cont :: rest =>
    cont.NonEmptyChoices ∧ GlobalType.NonEmptyChoicesBranches rest

end

@[simp] theorem GlobalType.nonEmptyChoices_end :
    GlobalType.end_.NonEmptyChoices ↔ True := by rfl
@[simp] theorem GlobalType.nonEmptyChoices_mu (X : RecVar) (v : String) (τ : BaseType)
    (φ : RefProp) (e₀ : ArithExpr) (body : GlobalType) :
    (GlobalType.mu X v τ φ e₀ body).NonEmptyChoices ↔ body.NonEmptyChoices := by rfl
@[simp] theorem GlobalType.nonEmptyChoices_recur (X : RecVar) (e : ArithExpr) :
    (GlobalType.recur X e).NonEmptyChoices ↔ True := by rfl
@[simp] theorem GlobalType.nonEmptyChoicesBranches_nil :
    GlobalType.NonEmptyChoicesBranches [] ↔ True := by rfl

/-- Characterization of `NonEmptyChoices` on a `choice` node. -/
theorem GlobalType.nonEmptyChoices_choice_iff (s r : Participant) (bs : List ChoiceBranch) :
    (GlobalType.choice s r bs).NonEmptyChoices ↔
      0 < bs.length ∧ GlobalType.NonEmptyChoicesBranches bs := by rfl

/-- Characterization of `NonEmptyChoicesBranches` on a cons list. -/
theorem GlobalType.nonEmptyChoicesBranches_cons_iff (b : ChoiceBranch)
    (rest : List ChoiceBranch) :
    GlobalType.NonEmptyChoicesBranches (b :: rest) ↔
      b.cont.NonEmptyChoices ∧ GlobalType.NonEmptyChoicesBranches rest := by
  cases b
  rfl

/-- Kind of an IR graph edge: an observable participant-to-participant communication step or an
internal (non-communicating, `ε` / `"RECUR"`) control transition (`main.tex:441, 453`). -/
inductive TransitionKind : Type where
  /-- Communicating transition observed from `sender` to `receiver`. -/
  | comm (sender receiver : Participant) : TransitionKind
  /-- Internal non-communicating (`ε` / `"RECUR"`) transition. -/
  | internal : TransitionKind
  deriving DecidableEq, Repr

/-- Directed edge in Platum's Intermediate Representation (IR) graph (`main.tex:412, 472, 587`). -/
@[ext]
structure IRTransition : Type where
  /-- Whether this edge represents an observed message or an internal `ε` transition. -/
  kind : TransitionKind
  /-- Transition label (`"RECUR"` for internal recursion transitions; message label otherwise). -/
  label : Label
  /-- Local payload variable names (`Γ_local`) bound when observing this message. -/
  payloadVars : List String
  /-- Extracted refinement guard predicate checked before taking the transition. -/
  guard : RefProp
  /-- Persistent monitor context updates executed upon taking this transition. -/
  ctxUpdates : List (String × ArithExpr)
  /-- Target state identifier (`t_{target}`, `main.tex:472`). -/
  target : StateId
  deriving DecidableEq, Repr

/-- Node in Platum's Intermediate Representation (IR) graph (`main.tex:412, 465, 472`). -/
@[ext]
structure IRState : Type where
  /-- Unique identifier of this protocol state (`s.id`, `main.tex:472`). -/
  id : StateId
  /-- Whether this state represents protocol termination (`s_{isEnd}`, `main.tex:465`). -/
  isEnd : Bool
  /-- Whether this state is the entry header of a `μ`-binder (`main.tex:452-455`). -/
  isMu : Bool
  /-- Outgoing transitions from this state (`s_{transitions}`, `main.tex:465, 472`). -/
  transitions : List IRTransition
  deriving DecidableEq, Repr

/-- Finite directed Intermediate Representation (IR) graph `P` materialized from a global RMPST
(`main.tex:412-415, 515-518`). -/
@[ext]
structure IRGraph : Type where
  /-- Entry state identifier of the protocol monitor. -/
  entry : StateId
  /-- List of protocol states (`P_{states}`, `main.tex:465, 472`). -/
  states : List IRState
  deriving DecidableEq, Repr

/-- List of all state identifiers defined in `P`. -/
def IRGraph.stateIds (P : IRGraph) : List StateId :=
  P.states.map (·.id)

/-- List of all transition labels occurring across all states in `P`. -/
def IRGraph.allLabels (P : IRGraph) : List Label :=
  P.states.flatMap fun s ↦ s.transitions.map (·.label)

@[simp] theorem IRGraph.stateIds_mk (entry : StateId) (states : List IRState) :
    (IRGraph.mk entry states).stateIds = states.map (·.id) := by rfl

@[simp] theorem IRGraph.allLabels_mk (entry : StateId) (states : List IRState) :
    (IRGraph.mk entry states).allLabels =
      states.flatMap fun s ↦ s.transitions.map (·.label) := by rfl

/-- Look up a state by identifier in `P`. -/
def IRGraph.findState (P : IRGraph) (sid : StateId) : Option IRState :=
  P.states.find? fun s ↦ s.id == sid

@[simp] theorem IRGraph.findState_mk (entry : StateId) (states : List IRState) (sid : StateId) :
    (IRGraph.mk entry states).findState sid = states.find? fun s ↦ s.id == sid := by rfl

/-- Single-step internal (non-communicating, `ε`) transition relation on state identifiers of `P`
(`main.tex:453-455`). -/
def IRGraph.EpsStep (P : IRGraph) (u v : StateId) : Prop :=
  ∃ s ∈ P.states, s.id = u ∧ ∃ t ∈ s.transitions, t.kind = .internal ∧ t.target = v

/-- Membership in `P.stateIds` characterizes defined state identifiers of `P`. -/
theorem IRGraph.mem_stateIds_iff (P : IRGraph) (sid : StateId) :
    sid ∈ P.stateIds ↔ ∃ s ∈ P.states, s.id = sid := by
  simp [IRGraph.stateIds]

/-- Membership in `P.allLabels` characterizes transition labels occurring in `P`. -/
theorem IRGraph.mem_allLabels_iff (P : IRGraph) (lbl : Label) :
    lbl ∈ P.allLabels ↔ ∃ s ∈ P.states, ∃ t ∈ s.transitions, t.label = lbl := by
  simp [IRGraph.allLabels]

/-- Any state returned by `findState` belongs to `P.states` and has the requested identifier. -/
theorem IRGraph.mem_of_findState_eq_some {P : IRGraph} {sid : StateId} {s : IRState}
    (h : P.findState sid = some s) : s ∈ P.states ∧ s.id = sid := by
  unfold IRGraph.findState at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  exact ⟨hmem, beq_iff_eq.mp hpred⟩

/-- When `P.stateIds` has no duplicates, `findState` recovers every member state `s ∈ P.states`
uniquely. -/
theorem IRGraph.findState_eq_some_of_mem {P : IRGraph} (hnodup : P.stateIds.Nodup)
    {s : IRState} (hs : s ∈ P.states) : P.findState s.id = some s := by
  rcases P with ⟨entry, states⟩
  unfold IRGraph.findState
  unfold IRGraph.stateIds at hnodup
  dsimp only at hnodup hs ⊢
  induction states with
  | nil => cases hs
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp hs with rfl | htl
    · simp
    · have hne : hd.id ≠ s.id := by
        intro heq
        exact hnodup.1 ⟨s, htl, heq.symm⟩
      have hbeq : (hd.id == s.id) = false := beq_eq_false_iff_ne.mpr hne
      simp [hbeq, ih hnodup.2 htl]

/-- Under unique state identifiers, `findState` matches membership with the requested ID. -/
theorem IRGraph.findState_eq_some_iff {P : IRGraph} (hnodup : P.stateIds.Nodup)
    (sid : StateId) (s : IRState) :
    P.findState sid = some s ↔ s ∈ P.states ∧ s.id = sid := by
  constructor
  · exact P.mem_of_findState_eq_some
  · rintro ⟨hs, rfl⟩
    exact P.findState_eq_some_of_mem hnodup hs

/-- The number of state identifiers equals the number of states in `P`. -/
@[simp]
theorem IRGraph.stateIds_length (P : IRGraph) : P.stateIds.length = P.states.length := by
  simp [IRGraph.stateIds]

/-- Every state identifier in `P.stateIds` resolves to some state under `findState`. -/
theorem IRGraph.exists_findState_of_mem_stateIds {P : IRGraph} {sid : StateId}
    (h : sid ∈ P.stateIds) : ∃ s, P.findState sid = some s ∧ s ∈ P.states ∧ s.id = sid := by
  rcases (P.mem_stateIds_iff sid).mp h with ⟨s₀, hs₀, hid₀⟩
  have hex : ∃ s ∈ P.states, (s.id == sid) = true := ⟨s₀, hs₀, beq_iff_eq.mpr hid₀⟩
  rcases Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex) with ⟨s, hs⟩
  have hres := P.mem_of_findState_eq_some hs
  exact ⟨s, hs, hres.1, hres.2⟩

/-- Characterization of single-step internal (`ε`) transitions in `P`. -/
theorem IRGraph.epsStep_iff (P : IRGraph) (u v : StateId) :
    P.EpsStep u v ↔
      ∃ s ∈ P.states, s.id = u ∧ ∃ t ∈ s.transitions, t.kind = .internal ∧ t.target = v := by
  rfl

end Papers.arxiv_2604_03886
