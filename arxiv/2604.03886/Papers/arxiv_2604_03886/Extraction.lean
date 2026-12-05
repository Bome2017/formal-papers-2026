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

public import Papers.arxiv_2604_03886.WellFormedness
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ext

/-!
# Platum Extraction Semantics, Reification, and AST-to-IR Compilation

Formalizes Section 4.1 of Platum (`arXiv:2604.03886`, `main.tex:488-518`):
- Meta-F* reflected term view (`FStarTerm`, `FStarSort`, `FStarBinder`);
- Reification `\mathcal{R}` (`reifyArith`, `reifyProp`) confirming decidable boolean refinement
  propositions and rejecting unsupported terms (`main.tex:498, 512-513`);
- Binder extraction `\mathcal{E}(b)` (`extractBinder`, `main.tex:505-510`) decoupling base
  storage types from refinement predicates;
- AST-to-IR graph compilation `extractIRGraph` materializing a global RMPST into a finite
  directed `IRGraph` (`main.tex:412, 515-518`), together with full structural preservation
  theorems showing that well-formed global types compile to IR graphs passing all four checks
  (Checks 1--4) and full `ε`-acyclicity.

## Main definitions

- `FStarTerm`, `FStarSort`, `FStarBinder`, `ExtractedBinder`
- `evalFStarInt`, `evalFStarBool`, `reifyArith`, `reifyProp`, `extractBinder`
- `extractIRGraph`: compiles `GlobalType` into `IRGraph`

## Main results

- `reifyArith_sound`, `reifyProp_sound`, `extractBinder_sound`, `reifyProp_tvUnsupported`
- `extractIRGraph_stateIds_nodup`, `extractIRGraph_entry_mem`
- `extractIRGraph_uniqueLabels_iff`, `extractIRGraph_epsAcyclic`, `extractIRGraph_guarded`,
  `extractIRGraph_progress`, `extractIRGraph_valid`, `extractIRGraph_wellFormed`
-/

public section

namespace Papers.arxiv_2604_03886

/-! ### Meta-F* Reflected Term View and Reification (`main.tex:495-513`) -/

/-- Meta-F* reflected AST term view inspected by Platum's reification pass `\mathcal{R}`
(`main.tex:506-513, 554-564`). -/
inductive FStarTerm : Type where
  /-- Variable reference (`Tv_Var`). -/
  | tvVar (name : String) : FStarTerm
  /-- Integer literal constant (`Tv_Const`). -/
  | tvConstInt (val : ℤ) : FStarTerm
  /-- Boolean literal constant (`Tv_Const`). -/
  | tvConstBool (val : Bool) : FStarTerm
  /-- Logical conjunction (`Prims.op_Logical_And`). -/
  | opLogicalAnd (lhs rhs : FStarTerm) : FStarTerm
  /-- Logical disjunction (`Prims.op_Logical_Or`). -/
  | opLogicalOr (lhs rhs : FStarTerm) : FStarTerm
  /-- Logical negation (`Prims.op_Negation`). -/
  | opNegation (arg : FStarTerm) : FStarTerm
  /-- Equality comparison (`Prims.op_Equality`). -/
  | opEquality (lhs rhs : FStarTerm) : FStarTerm
  /-- Inequality comparison (`Prims.op_disEquality`). -/
  | opNotEqual (lhs rhs : FStarTerm) : FStarTerm
  /-- Strict less-than (`Prims.op_LessThan`). -/
  | opLessThan (lhs rhs : FStarTerm) : FStarTerm
  /-- Less-than-or-equal (`Prims.op_LessThanOrEqual`). -/
  | opLessThanOrEqual (lhs rhs : FStarTerm) : FStarTerm
  /-- Strict greater-than (`Prims.op_GreaterThan`). -/
  | opGreaterThan (lhs rhs : FStarTerm) : FStarTerm
  /-- Greater-than-or-equal (`Prims.op_GreaterThanOrEqual`). -/
  | opGreaterThanOrEqual (lhs rhs : FStarTerm) : FStarTerm
  /-- Integer addition (`Prims.op_Addition`). -/
  | opAddition (lhs rhs : FStarTerm) : FStarTerm
  /-- Integer subtraction (`Prims.op_Subtraction`). -/
  | opSubtraction (lhs rhs : FStarTerm) : FStarTerm
  /-- Integer multiplication (`Prims.op_Multiply`). -/
  | opMultiply (lhs rhs : FStarTerm) : FStarTerm
  /-- Integer division (`Prims.op_Division`). -/
  | opDivision (lhs rhs : FStarTerm) : FStarTerm
  /-- Non-decidable or unsupported F* term (e.g., quantifiers or higher-order lambdas) rejected
  during reification (`main.tex:498`). -/
  | tvUnsupported (tag : String) : FStarTerm
  deriving DecidableEq, Repr

/-- Reflected sort of a Meta-F* binder (`main.tex:506-509`). -/
inductive FStarSort : Type where
  /-- Unrefined base sort `τ`. -/
  | base (ty : BaseType) : FStarSort
  /-- Refinement sort `Tv_Refine(x : τ_base, φ)` (`main.tex:507`). -/
  | tvRefine (var : String) (baseTy : BaseType) (pred : FStarTerm) : FStarSort
  deriving Repr

/-- Functional binder inspected by Platum's extraction function `\mathcal{E}(b)`
(`main.tex:503-510`). -/
@[ext]
structure FStarBinder : Type where
  /-- Binder variable name. -/
  name : String
  /-- Reflected sort (either unrefined or `Tv_Refine`). -/
  sort : FStarSort
  deriving Repr

/-- Decoupled output `(x, τ_base, φ)` produced by `\mathcal{E}(b)` (`main.tex:506-509`). -/
@[ext]
structure ExtractedBinder : Type where
  /-- Variable name. -/
  var : String
  /-- Extracted unrefined C-compatible base storage type. -/
  baseTy : BaseType
  /-- Extracted decidable refinement guard (`true` for unrefined binders). -/
  guard : RefProp
  deriving Repr

/-- Denotational integer semantics of a reflected F* arithmetic term under `ρ`. -/
def evalFStarInt (ρ : Env) : FStarTerm → Option ℤ
  | .tvVar x => some (ρ x)
  | .tvConstInt n => some n
  | .opAddition l r =>
    match evalFStarInt ρ l, evalFStarInt ρ r with
    | some a, some b => some (a + b)
    | _, _ => none
  | .opSubtraction l r =>
    match evalFStarInt ρ l, evalFStarInt ρ r with
    | some a, some b => some (a - b)
    | _, _ => none
  | .opMultiply l r =>
    match evalFStarInt ρ l, evalFStarInt ρ r with
    | some a, some b => some (a * b)
    | _, _ => none
  | .opDivision l r =>
    match evalFStarInt ρ l, evalFStarInt ρ r with
    | some a, some b => some (Int.tdiv a b)
    | _, _ => none
  | _ => none

/-- Denotational boolean semantics of a reflected F* refinement term under `ρ`. -/
def evalFStarBool (ρ : Env) : FStarTerm → Option Bool
  | .tvConstBool b => some b
  | .opLogicalAnd l r =>
    match evalFStarBool ρ l, evalFStarBool ρ r with
    | some a, some b => some (a && b)
    | _, _ => none
  | .opLogicalOr l r =>
    match evalFStarBool ρ l, evalFStarBool ρ r with
    | some a, some b => some (a || b)
    | _, _ => none
  | .opNegation e => (evalFStarBool ρ e).map (!·)
  | .opEquality l r =>
    match evalFStarInt ρ l, evalFStarInt ρ r with
    | some a, some b => some (decide (a = b))
    | _, _ => none
  | .opNotEqual l r =>
    match evalFStarInt ρ l, evalFStarInt ρ r with
    | some a, some b => some (decide (a ≠ b))
    | _, _ => none
  | .opLessThan l r =>
    match evalFStarInt ρ l, evalFStarInt ρ r with
    | some a, some b => some (decide (a < b))
    | _, _ => none
  | .opLessThanOrEqual l r =>
    match evalFStarInt ρ l, evalFStarInt ρ r with
    | some a, some b => some (decide (a ≤ b))
    | _, _ => none
  | .opGreaterThan l r =>
    match evalFStarInt ρ l, evalFStarInt ρ r with
    | some a, some b => some (decide (a > b))
    | _, _ => none
  | .opGreaterThanOrEqual l r =>
    match evalFStarInt ρ l, evalFStarInt ρ r with
    | some a, some b => some (decide (a ≥ b))
    | _, _ => none
  | _ => none

/-- Reification `\mathcal{R}` on arithmetic subterms (`main.tex:512-513`). -/
def reifyArith : FStarTerm → Option ArithExpr
  | .tvVar x => some (.var x)
  | .tvConstInt n => some (.const n)
  | .opAddition l r => do
    let l' ← reifyArith l
    let r' ← reifyArith r
    some (.binOp .add l' r')
  | .opSubtraction l r => do
    let l' ← reifyArith l
    let r' ← reifyArith r
    some (.binOp .sub l' r')
  | .opMultiply l r => do
    let l' ← reifyArith l
    let r' ← reifyArith r
    some (.binOp .mul l' r')
  | .opDivision l r => do
    let l' ← reifyArith l
    let r' ← reifyArith r
    some (.binOp .div l' r')
  | _ => none

/-- Reification `\mathcal{R}` on boolean refinement formulas (`main.tex:498, 512-513`). -/
def reifyProp : FStarTerm → Option RefProp
  | .tvConstBool b => some (.boolConst b)
  | .opLogicalAnd l r => do
    let l' ← reifyProp l
    let r' ← reifyProp r
    some (.and l' r')
  | .opLogicalOr l r => do
    let l' ← reifyProp l
    let r' ← reifyProp r
    some (.or l' r')
  | .opNegation e => do
    let e' ← reifyProp e
    some (.not e')
  | .opEquality l r => do
    let l' ← reifyArith l
    let r' ← reifyArith r
    some (.rel .eq l' r')
  | .opNotEqual l r => do
    let l' ← reifyArith l
    let r' ← reifyArith r
    some (.rel .ne l' r')
  | .opLessThan l r => do
    let l' ← reifyArith l
    let r' ← reifyArith r
    some (.rel .lt l' r')
  | .opLessThanOrEqual l r => do
    let l' ← reifyArith l
    let r' ← reifyArith r
    some (.rel .le l' r')
  | .opGreaterThan l r => do
    let l' ← reifyArith l
    let r' ← reifyArith r
    some (.rel .gt l' r')
  | .opGreaterThanOrEqual l r => do
    let l' ← reifyArith l
    let r' ← reifyArith r
    some (.rel .ge l' r')
  | _ => none

@[simp] theorem reifyArith_tvVar (x : String) : reifyArith (.tvVar x) = some (.var x) := by rfl
@[simp] theorem reifyArith_tvConstInt (n : ℤ) :
    reifyArith (.tvConstInt n) = some (.const n) := by rfl
@[simp] theorem reifyProp_tvConstBool (b : Bool) :
    reifyProp (.tvConstBool b) = some (.boolConst b) := by rfl
@[simp] theorem reifyProp_tvUnsupported (tag : String) :
    reifyProp (.tvUnsupported tag) = none := by rfl

@[simp] theorem reifyProp_opLogicalAnd (l r : FStarTerm) :
    reifyProp (.opLogicalAnd l r) =
      (do let l' ← reifyProp l; let r' ← reifyProp r; some (.and l' r')) := by rfl
@[simp] theorem reifyProp_opGreaterThan (l r : FStarTerm) :
    reifyProp (.opGreaterThan l r) =
      (do let l' ← reifyArith l; let r' ← reifyArith r; some (.rel .gt l' r')) := by rfl
@[simp] theorem reifyProp_opLessThan (l r : FStarTerm) :
    reifyProp (.opLessThan l r) =
      (do let l' ← reifyArith l; let r' ← reifyArith r; some (.rel .lt l' r')) := by rfl

/-- Binder extraction function `\mathcal{E}(b)` (`main.tex:505-510`):
if `b.sort = Tv_Refine(x : τ_base, φ)`, yields `(x, τ_base, \mathcal{R}(φ))`;
otherwise yields `(b.name, τ, true)`. -/
def extractBinder (b : FStarBinder) : Option ExtractedBinder :=
  match b.sort with
  | .tvRefine x τ φ =>
    match reifyProp φ with
    | some rφ => some { var := x, baseTy := τ, guard := rφ }
    | none => none
  | .base τ => some { var := b.name, baseTy := τ, guard := .boolConst true }

/-- Equation for `\mathcal{E}(b)` on refined binders (`main.tex:507`). -/
theorem extractBinder_refine (name x : String) (τ : BaseType) (φ : FStarTerm) (rφ : RefProp)
    (hr : reifyProp φ = some rφ) :
    extractBinder { name := name, sort := .tvRefine x τ φ } =
      some { var := x, baseTy := τ, guard := rφ } := by
  simp [extractBinder, hr]

/-- Equation for `\mathcal{E}(b)` on unrefined binders (`main.tex:508`). -/
@[simp]
theorem extractBinder_unrefined (x : String) (τ : BaseType) :
    extractBinder { name := x, sort := .base τ } =
      some { var := x, baseTy := τ, guard := .boolConst true } := by rfl

/-- Reification of arithmetic F* terms preserves denotational semantics exactly. -/
theorem reifyArith_sound {t : FStarTerm} {e : ArithExpr} (h : reifyArith t = some e) (ρ : Env) :
    evalFStarInt ρ t = some (evalArith ρ e) := by
  induction t generalizing e with
  | tvVar x =>
    simp only [reifyArith, Option.some.injEq] at h
    subst h
    simp [evalFStarInt]
  | tvConstInt n =>
    simp only [reifyArith, Option.some.injEq] at h
    subst h
    simp [evalFStarInt]
  | opAddition l r ihl ihr =>
    simp only [reifyArith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨l', hl', r', hr', rfl⟩
    simp [evalFStarInt, ihl hl', ihr hr']
  | opSubtraction l r ihl ihr =>
    simp only [reifyArith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨l', hl', r', hr', rfl⟩
    simp [evalFStarInt, ihl hl', ihr hr']
  | opMultiply l r ihl ihr =>
    simp only [reifyArith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨l', hl', r', hr', rfl⟩
    simp [evalFStarInt, ihl hl', ihr hr']
  | opDivision l r ihl ihr =>
    simp only [reifyArith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨l', hl', r', hr', rfl⟩
    simp [evalFStarInt, ihl hl', ihr hr']
  | tvConstBool _ | opLogicalAnd _ _ | opLogicalOr _ _ | opNegation _ | opEquality _ _
  | opNotEqual _ _ | opLessThan _ _ | opLessThanOrEqual _ _ | opGreaterThan _ _
  | opGreaterThanOrEqual _ _ | tvUnsupported _ =>
    simp [reifyArith] at h

/-- Reification `\mathcal{R}` of boolean refinement formulas preserves denotational semantics
exactly (`main.tex:513`). -/
theorem reifyProp_sound {t : FStarTerm} {φ : RefProp} (h : reifyProp t = some φ) (ρ : Env) :
    evalFStarBool ρ t = some (evalRefProp ρ φ) := by
  induction t generalizing φ with
  | tvConstBool b =>
    simp only [reifyProp, Option.some.injEq] at h
    subst h
    simp [evalFStarBool]
  | opLogicalAnd l r ihl ihr =>
    simp only [reifyProp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨l', hl', r', hr', rfl⟩
    simp [evalFStarBool, ihl hl', ihr hr']
  | opLogicalOr l r ihl ihr =>
    simp only [reifyProp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨l', hl', r', hr', rfl⟩
    simp [evalFStarBool, ihl hl', ihr hr']
  | opNegation e ih =>
    simp only [reifyProp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨e', he', rfl⟩
    simp [evalFStarBool, ih he']
  | opEquality l r =>
    simp only [reifyProp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨l', hl', r', hr', rfl⟩
    simp [evalFStarBool, reifyArith_sound hl' ρ, reifyArith_sound hr' ρ]
  | opNotEqual l r =>
    simp only [reifyProp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨l', hl', r', hr', rfl⟩
    simp [evalFStarBool, reifyArith_sound hl' ρ, reifyArith_sound hr' ρ]
  | opLessThan l r =>
    simp only [reifyProp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨l', hl', r', hr', rfl⟩
    simp [evalFStarBool, reifyArith_sound hl' ρ, reifyArith_sound hr' ρ]
  | opLessThanOrEqual l r =>
    simp only [reifyProp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨l', hl', r', hr', rfl⟩
    simp [evalFStarBool, reifyArith_sound hl' ρ, reifyArith_sound hr' ρ]
  | opGreaterThan l r =>
    simp only [reifyProp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨l', hl', r', hr', rfl⟩
    simp [evalFStarBool, reifyArith_sound hl' ρ, reifyArith_sound hr' ρ]
  | opGreaterThanOrEqual l r =>
    simp only [reifyProp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨l', hl', r', hr', rfl⟩
    simp [evalFStarBool, reifyArith_sound hl' ρ, reifyArith_sound hr' ρ]
  | tvVar _ | tvConstInt _ | opAddition _ _ | opSubtraction _ _ | opMultiply _ _
  | opDivision _ _ | tvUnsupported _ =>
    simp [reifyProp] at h

/-- Soundness of binder extraction `\mathcal{E}(b)` (`main.tex:506-513`): extracted refinement
guards agree identically with the source Meta-F* refinement semantics. -/
theorem extractBinder_sound {b : FStarBinder} {eb : ExtractedBinder}
    (h : extractBinder b = some eb) (ρ : Env) :
    match b.sort with
    | .tvRefine x τ φ =>
      eb.var = x ∧ eb.baseTy = τ ∧ evalFStarBool ρ φ = some (evalRefProp ρ eb.guard)
    | .base τ => eb.var = b.name ∧ eb.baseTy = τ ∧ evalRefProp ρ eb.guard = true := by
  cases hs : b.sort with
  | base τ =>
    simp only [extractBinder, hs, Option.some.injEq] at h
    subst h
    simp
  | tvRefine x τ φ =>
    simp only [extractBinder, hs] at h
    cases hr : reifyProp φ with
    | none => simp [hr] at h
    | some rφ =>
      simp only [hr, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, reifyProp_sound hr ρ⟩

/-! ### GlobalType-to-IRGraph Compilation (`main.tex:412, 515-518`) -/

private structure RecEntry : Type where
  recVar : RecVar
  targetId : StateId
  binderVar : String
  refinement : RefProp

private def lookupRec (env : List RecEntry) (X : RecVar) : Option RecEntry :=
  env.find? fun e ↦ e.recVar == X

private theorem lookupRec_isSome_of_mem {env : List RecEntry} {X : RecVar}
    (h : X ∈ env.map (·.recVar)) :
    ∃ e ∈ env, lookupRec env X = some e ∧ e.recVar = X := by
  rcases List.mem_map.mp h with ⟨e₀, he₀, hid₀⟩
  have hex : ∃ e ∈ env, (e.recVar == X) = true := ⟨e₀, he₀, beq_iff_eq.mpr hid₀⟩
  rcases Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex) with ⟨e, he⟩
  have hpred := List.find?_some he
  exact ⟨e, List.mem_of_find?_eq_some he, he, beq_iff_eq.mp hpred⟩

private def markMuState (sid : StateId) : List IRState → List IRState
  | [] => []
  | s :: rest =>
    (if s.id == sid then { s with isMu := true } else s) :: markMuState sid rest

private theorem markMuState_map_id (sid : StateId) (sts : List IRState) :
    (markMuState sid sts).map (·.id) = sts.map (·.id) := by
  induction sts with
  | nil => rfl
  | cons s rest ih =>
    by_cases h : s.id = sid
    · simp [markMuState, h, ih]
    · have hb : (s.id == sid) = false := beq_eq_false_iff_ne.mpr h
      simp [markMuState, hb, ih]

private theorem markMuState_allLabels (sid : StateId) (sts : List IRState) :
    (markMuState sid sts).flatMap (fun s ↦ s.transitions.map (·.label)) =
      sts.flatMap (fun s ↦ s.transitions.map (·.label)) := by
  induction sts with
  | nil => rfl
  | cons s rest ih =>
    by_cases h : s.id = sid
    · simp [markMuState, h, ih]
    · have hb : (s.id == sid) = false := beq_eq_false_iff_ne.mpr h
      simp [markMuState, hb, ih]

private theorem mem_markMuState_iff (sid : StateId) (sts : List IRState) (s' : IRState) :
    s' ∈ markMuState sid sts ↔
      ∃ s ∈ sts, s' = if s.id == sid then { s with isMu := true } else s := by
  induction sts with
  | nil => simp [markMuState]
  | cons s rest ih =>
    simp only [markMuState, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨s₀, hs₀, rfl⟩)
      · exact ⟨s, Or.inl rfl, rfl⟩
      · exact ⟨s₀, Or.inr hs₀, rfl⟩
    · rintro ⟨s₀, rfl | hs₀, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s₀, hs₀, rfl⟩

mutual

private def compileGlobal (nextId : StateId) (recEnv : List RecEntry) :
    GlobalType → StateId × List IRState
  | .end_ =>
    (nextId + 1, [{ id := nextId, isEnd := true, isMu := false, transitions := [] }])
  | .choice sender receiver branches =>
    let res := compileBranches (nextId + 1) recEnv sender receiver branches
    let choiceState : IRState :=
      { id := nextId, isEnd := false, isMu := false, transitions := res.2.1 }
    (res.1, choiceState :: res.2.2)
  | .mu X v _ φ e₀ body =>
    let bodyId := nextId + 1
    let res := compileGlobal bodyId (RecEntry.mk X bodyId v φ :: recEnv) body
    let initTr : IRTransition :=
      { kind := .internal, label := recurLabel, payloadVars := [],
        guard := φ.subst v e₀, ctxUpdates := [(v, e₀)], target := bodyId }
    let initState : IRState :=
      { id := nextId, isEnd := false, isMu := false, transitions := [initTr] }
    (res.1, initState :: markMuState bodyId res.2)
  | .recur X e =>
    let tr : IRTransition :=
      match lookupRec recEnv X with
      | some entry =>
        { kind := .internal, label := recurLabel, payloadVars := [],
          guard := entry.refinement.subst entry.binderVar e,
          ctxUpdates := [(entry.binderVar, e)], target := entry.targetId }
      | none =>
        { kind := .internal, label := recurLabel, payloadVars := [],
          guard := .boolConst false, ctxUpdates := [], target := nextId + 1 }
    (nextId + 1, [{ id := nextId, isEnd := false, isMu := false, transitions := [tr] }])

private def compileBranches (nextId : StateId) (recEnv : List RecEntry)
    (sender receiver : Participant) :
    List ChoiceBranch → StateId × List IRTransition × List IRState
  | [] => (nextId, [], [])
  | .mk lbl vars _ φ cont :: rest =>
    let contRes := compileGlobal nextId recEnv cont
    let tr : IRTransition :=
      { kind := .comm sender receiver, label := lbl, payloadVars := vars, guard := φ,
        ctxUpdates := vars.map fun v ↦ (v, .var v), target := nextId }
    let restRes := compileBranches contRes.1 recEnv sender receiver rest
    (restRes.1, tr :: restRes.2.1, contRes.2 ++ restRes.2.2)

end

/-- Materialize a global RMPST `G` into its Intermediate Representation graph (`main.tex:412,
515-518`). -/
def extractIRGraph (G : GlobalType) : IRGraph :=
  { entry := 0, states := (compileGlobal 0 [] G).2 }

/-! ### Structural Preservation Proofs for `extractIRGraph` -/

private theorem range'_append_eq (s m n : ℕ) :
    List.range' s m ++ List.range' (s + m) n = List.range' s (m + n) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.cons_append, show s + (m + 1) = (s + 1) + m by omega, ih,
      show m + 1 + n = (m + n) + 1 by omega, List.range'_succ]

private theorem nat_sub_eq_succ_add_one {a b : ℕ} (h : b + 1 ≤ a) :
    a - b = (a - (b + 1)) + 1 := by
  omega

private theorem nat_add_sub_of_le {a b : ℕ} (h : a ≤ b) :
    a + (b - a) = b := by
  omega

private theorem nat_sub_add_sub {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    (b - a) + (c - b) = c - a := by
  omega

mutual

private theorem compileGlobal_ids (nextId : StateId) (recEnv : List RecEntry) :
    ∀ G : GlobalType,
      nextId < (compileGlobal nextId recEnv G).1 ∧
        (compileGlobal nextId recEnv G).2.map (·.id) =
          List.range' nextId ((compileGlobal nextId recEnv G).1 - nextId)
  | .end_ => by simp [compileGlobal]
  | .choice sender receiver branches => by
    rcases compileBranches_ids (nextId + 1) recEnv sender receiver branches with ⟨hbr1, hbr2⟩
    simp only [compileGlobal, List.map_cons]
    refine ⟨Nat.lt_of_succ_le hbr1, ?_⟩
    rw [hbr2, nat_sub_eq_succ_add_one hbr1, List.range'_succ]
  | .mu X v _ φ _ body => by
    rcases compileGlobal_ids (nextId + 1)
      (RecEntry.mk X (nextId + 1) v φ :: recEnv) body with ⟨hbd1, hbd2⟩
    simp only [compileGlobal, List.map_cons, markMuState_map_id]
    refine ⟨Nat.lt_trans (Nat.lt_succ_self nextId) hbd1, ?_⟩
    rw [hbd2, nat_sub_eq_succ_add_one (le_of_lt hbd1), List.range'_succ]
  | .recur X e => by simp [compileGlobal]

private theorem compileBranches_ids (nextId : StateId) (recEnv : List RecEntry)
    (sender receiver : Participant) :
    ∀ bs : List ChoiceBranch,
      nextId ≤ (compileBranches nextId recEnv sender receiver bs).1 ∧
        (compileBranches nextId recEnv sender receiver bs).2.2.map (·.id) =
          List.range' nextId ((compileBranches nextId recEnv sender receiver bs).1 - nextId)
  | [] => by simp [compileBranches]
  | .mk _ _ _ _ cont :: rest => by
    rcases compileGlobal_ids nextId recEnv cont with ⟨hc1, hc2⟩
    rcases compileBranches_ids (compileGlobal nextId recEnv cont).1 recEnv sender receiver rest with
      ⟨hr1, hr2⟩
    simp only [compileBranches, List.map_append]
    refine ⟨le_trans (le_of_lt hc1) hr1, ?_⟩
    rw [hc2, hr2]
    let mid : ℕ := (compileGlobal nextId recEnv cont).1
    let endId : ℕ := (compileBranches (compileGlobal nextId recEnv cont).1 recEnv sender receiver
      rest).1
    have hstep := range'_append_eq nextId (mid - nextId) (endId - mid)
    rw [nat_add_sub_of_le (le_of_lt hc1), nat_sub_add_sub (le_of_lt hc1) hr1] at hstep
    exact hstep

end

/-- Every extracted IR graph has duplicate-free state identifiers. -/
theorem extractIRGraph_stateIds_nodup (G : GlobalType) :
    (extractIRGraph G).stateIds.Nodup := by
  have h := (compileGlobal_ids 0 [] G).2
  unfold extractIRGraph
  rw [IRGraph.stateIds_mk, h]
  exact List.nodup_range'

/-- The entry state `0` is always a defined state in `extractIRGraph G`. -/
theorem extractIRGraph_entry_mem (G : GlobalType) :
    (extractIRGraph G).entry ∈ (extractIRGraph G).stateIds := by
  rcases compileGlobal_ids 0 [] G with ⟨h1, h2⟩
  unfold extractIRGraph
  rw [IRGraph.stateIds_mk, h2]
  simp only [List.mem_range']
  exact ⟨0, by omega, rfl⟩

/-! #### Preservation of Check 1 (Label Uniqueness) -/

private abbrev nonRecurFilter (l : List Label) : List Label :=
  l.filter fun x ↦ decide (x ≠ recurLabel)

private theorem nonRecurFilter_recur : nonRecurFilter [recurLabel] = [] := by
  simp [nonRecurFilter]

mutual

private theorem compileGlobal_labels_perm (nextId : StateId) (recEnv : List RecEntry) :
    ∀ G : GlobalType,
      List.Perm
        (nonRecurFilter ((compileGlobal nextId recEnv G).2.flatMap fun s ↦
          s.transitions.map (·.label)))
        (nonRecurFilter G.allLabels)
  | .end_ => by simp [compileGlobal, nonRecurFilter]
  | .choice sender receiver branches => by
    have hbr := compileBranches_labels_perm (nextId + 1) recEnv sender receiver branches
    simpa [compileGlobal, GlobalType.allLabels_choice, nonRecurFilter, List.filter_append] using hbr
  | .mu X v τ φ e₀ body => by
    have hbd := compileGlobal_labels_perm (nextId + 1)
      ({ recVar := X, targetId := nextId + 1, binderVar := v, refinement := φ } :: recEnv) body
    simpa [compileGlobal, markMuState_allLabels, nonRecurFilter] using hbd
  | .recur X e => by
    cases hlu : lookupRec recEnv X <;> simp [compileGlobal, hlu, nonRecurFilter]

private theorem compileBranches_labels_perm (nextId : StateId) (recEnv : List RecEntry)
    (sender receiver : Participant) :
    ∀ bs : List ChoiceBranch,
      List.Perm
        (nonRecurFilter
          ((compileBranches nextId recEnv sender receiver bs).2.1.map (·.label) ++
            (compileBranches nextId recEnv sender receiver bs).2.2.flatMap
              fun s ↦ s.transitions.map (·.label)))
        (nonRecurFilter (GlobalType.allLabelsBranches bs))
  | [] => by simp [compileBranches, nonRecurFilter]
  | .mk lbl _ _ _ cont :: rest => by
    have hc := compileGlobal_labels_perm nextId recEnv cont
    have hr := compileBranches_labels_perm (compileGlobal nextId recEnv cont).1 recEnv
      sender receiver rest
    simp only [compileBranches, List.map_cons, List.flatMap_append, List.cons_append,
      GlobalType.allLabelsBranches_cons, ChoiceBranch.allLabels_mk, nonRecurFilter,
      List.filter_cons, List.filter_append] at hc hr ⊢
    let a := ((compileBranches (compileGlobal nextId recEnv cont).1 recEnv sender receiver
      rest).2.1.map (·.label)).filter (fun x ↦ decide (x ≠ recurLabel))
    let b := ((compileGlobal nextId recEnv cont).2.flatMap
      fun s ↦ s.transitions.map (·.label)).filter (fun x ↦ decide (x ≠ recurLabel))
    let c := ((compileBranches (compileGlobal nextId recEnv cont).1 recEnv sender receiver
      rest).2.2.flatMap fun s ↦ s.transitions.map (·.label)).filter
      (fun x ↦ decide (x ≠ recurLabel))
    have hmid : List.Perm (a ++ (b ++ c)) (b ++ (a ++ c)) := by
      have h1 : List.Perm (a ++ b) (b ++ a) := List.perm_append_comm
      simpa [List.append_assoc] using h1.append_right c
    have hstep : List.Perm (a ++ (b ++ c))
        ((cont.allLabels.filter fun x ↦ decide (x ≠ recurLabel)) ++
          ((GlobalType.allLabelsBranches rest).filter fun x ↦ decide (x ≠ recurLabel))) :=
      hmid.trans (hc.append hr)
    by_cases hlbl : lbl = recurLabel
    · subst hlbl
      simpa [a, b, c, List.append_assoc] using hstep
    · simpa [a, b, c, hlbl, List.append_assoc] using hstep.cons lbl

end

/-- Exact preservation of Check 1 (Label Uniqueness) under AST-to-IR compilation. -/
theorem extractIRGraph_uniqueLabels_iff (G : GlobalType) :
    checkGraphUniqueLabels (extractIRGraph G) = true ↔ checkUniqueGlobal G = true := by
  rw [checkGraphUniqueLabels_eq_true_iff, checkUniqueGlobal_eq_true_iff]
  unfold extractIRGraph
  rw [IRGraph.allLabels_mk]
  exact (compileGlobal_labels_perm 0 [] G).nodup_iff

/-! #### Preservation of Check 3 (Global Progress) -/

mutual

private theorem compileGlobal_progress (nextId : StateId) (recEnv : List RecEntry) :
    ∀ G : GlobalType, G.NonEmptyChoices →
      ∀ s ∈ (compileGlobal nextId recEnv G).2, s.isEnd = true ∨ 0 < s.transitions.length
  | .end_, _, s, hs => by
    simp only [compileGlobal, List.mem_singleton] at hs
    subst hs
    exact Or.inl rfl
  | .choice sender receiver branches, hne, s, hs => by
    rw [GlobalType.nonEmptyChoices_choice_iff] at hne
    simp only [compileGlobal, List.mem_cons] at hs
    rcases hs with rfl | hrest
    · right
      have hlen := compileBranches_tr_length (nextId + 1) recEnv sender receiver branches
      simpa [hlen] using hne.1
    · exact compileBranches_progress (nextId + 1) recEnv sender receiver branches hne.2 s hrest
  | .mu X v τ φ e₀ body, hne, s, hs => by
    simp only [GlobalType.nonEmptyChoices_mu] at hne
    simp only [compileGlobal, List.mem_cons] at hs
    rcases hs with rfl | hrest
    · exact Or.inr (by simp)
    · rcases (mem_markMuState_iff _ _ _).mp hrest with ⟨s₀, hs₀, rfl⟩
      have ih := compileGlobal_progress (nextId + 1)
        ({ recVar := X, targetId := nextId + 1, binderVar := v, refinement := φ } :: recEnv)
        body hne s₀ hs₀
      by_cases hid : s₀.id = nextId + 1
      · simpa [hid] using ih
      · have hb : (s₀.id == nextId + 1) = false := beq_eq_false_iff_ne.mpr hid
        simpa [hb] using ih
  | .recur X e, _, s, hs => by
    simp only [compileGlobal, List.mem_singleton] at hs
    subst hs
    exact Or.inr (by simp)

private theorem compileBranches_tr_length (nextId : StateId) (recEnv : List RecEntry)
    (sender receiver : Participant) :
    ∀ bs : List ChoiceBranch,
      (compileBranches nextId recEnv sender receiver bs).2.1.length = bs.length
  | [] => rfl
  | .mk _ _ _ _ cont :: rest => by
    simp [compileBranches,
      compileBranches_tr_length (compileGlobal nextId recEnv cont).1 recEnv sender receiver rest]

private theorem compileBranches_progress (nextId : StateId) (recEnv : List RecEntry)
    (sender receiver : Participant) :
    ∀ bs : List ChoiceBranch, GlobalType.NonEmptyChoicesBranches bs →
      ∀ s ∈ (compileBranches nextId recEnv sender receiver bs).2.2,
        s.isEnd = true ∨ 0 < s.transitions.length
  | [], _, _, hs => by cases hs
  | .mk _ _ _ _ cont :: rest, hne, s, hs => by
    rw [GlobalType.nonEmptyChoicesBranches_cons_iff] at hne
    simp only [ChoiceBranch.cont_mk] at hne
    simp only [compileBranches, List.mem_append] at hs
    rcases hs with hc | hr
    · exact compileGlobal_progress nextId recEnv cont hne.1 s hc
    · exact compileBranches_progress (compileGlobal nextId recEnv cont).1 recEnv sender receiver
        rest hne.2 s hr

end

/-- Preservation of Check 3 (Global Progress) under AST-to-IR compilation. -/
theorem extractIRGraph_progress {G : GlobalType} (hne : G.NonEmptyChoices) :
    checkProgress (extractIRGraph G) = true := by
  rw [checkProgress_eq_true_iff]
  exact compileGlobal_progress 0 [] G hne

/-! #### Preservation of Check 4 (Session Fidelity) -/

mutual

private theorem compileGlobal_targets_lt (nextId : StateId) (recEnv : List RecEntry)
    (henv : ∀ e ∈ recEnv, e.targetId ≤ nextId) :
    ∀ G : GlobalType, G.Closed (recEnv.map (·.recVar)) →
      ∀ s ∈ (compileGlobal nextId recEnv G).2, ∀ t ∈ s.transitions,
        t.target < (compileGlobal nextId recEnv G).1
  | .end_, _, s, hs, t, ht => by
    simp only [compileGlobal, List.mem_singleton] at hs
    subst hs
    cases ht
  | .choice sender receiver branches, hcl, s, hs, t, ht => by
    simp only [GlobalType.closed_choice] at hcl
    simp only [compileGlobal, List.mem_cons] at hs
    have hbr := compileBranches_targets_lt (nextId + 1) recEnv
      (fun e he ↦ Nat.le_succ_of_le (henv e he)) sender receiver branches hcl
    rcases hs with rfl | hrest
    · exact hbr.1 t ht
    · exact hbr.2 s hrest t ht
  | .mu X v _ φ _ body, hcl, s, hs, t, ht => by
    simp only [GlobalType.closed_mu] at hcl
    let recEnv' := RecEntry.mk X (nextId + 1) v φ :: recEnv
    have hids := compileGlobal_ids (nextId + 1) recEnv' body
    have henv' : ∀ e ∈ recEnv', e.targetId ≤ nextId + 1 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · exact le_rfl
      · exact Nat.le_succ_of_le (henv e hmem)
    simp only [compileGlobal, List.mem_cons] at hs
    rcases hs with rfl | hrest
    · simp only [List.mem_singleton] at ht
      subst ht
      exact hids.1
    · rcases (mem_markMuState_iff _ _ _).mp hrest with ⟨s₀, hs₀, rfl⟩
      have ht₀ : t ∈ s₀.transitions := by
        by_cases hid : s₀.id = nextId + 1
        · simpa [hid] using ht
        · have hb : (s₀.id == nextId + 1) = false := beq_eq_false_iff_ne.mpr hid
          simpa [hb] using ht
      exact compileGlobal_targets_lt (nextId + 1) recEnv' henv' body hcl s₀ hs₀ t ht₀
  | .recur X e, hcl, s, hs, t, ht => by
    simp only [GlobalType.closed_recur] at hcl
    rcases lookupRec_isSome_of_mem hcl with ⟨entry, hentry, hlu, _⟩
    simp only [compileGlobal, hlu, List.mem_singleton] at hs
    subst hs
    simp only [List.mem_singleton] at ht
    subst ht
    exact Nat.lt_succ_of_le (henv entry hentry)

private theorem compileBranches_targets_lt (nextId : StateId) (recEnv : List RecEntry)
    (henv : ∀ e ∈ recEnv, e.targetId ≤ nextId) (sender receiver : Participant) :
    ∀ bs : List ChoiceBranch, GlobalType.ClosedBranches (recEnv.map (·.recVar)) bs →
      (∀ t ∈ (compileBranches nextId recEnv sender receiver bs).2.1,
        t.target < (compileBranches nextId recEnv sender receiver bs).1) ∧
      (∀ s ∈ (compileBranches nextId recEnv sender receiver bs).2.2, ∀ t ∈ s.transitions,
        t.target < (compileBranches nextId recEnv sender receiver bs).1)
  | [], _ => ⟨(fun _ h ↦ by cases h), (fun _ h _ _ ↦ by cases h)⟩
  | .mk lbl vars ty φ cont :: rest, hcl => by
    rw [GlobalType.closedBranches_cons_iff] at hcl
    simp only [ChoiceBranch.cont_mk] at hcl
    have hcid := compileGlobal_ids nextId recEnv cont
    have hrid :=
      compileBranches_ids (compileGlobal nextId recEnv cont).1 recEnv sender receiver rest
    have hc := compileGlobal_targets_lt nextId recEnv henv cont hcl.1
    have hr := compileBranches_targets_lt (compileGlobal nextId recEnv cont).1 recEnv
      (fun e he ↦ le_trans (henv e he) (le_of_lt hcid.1)) sender receiver rest hcl.2
    simp only [compileBranches]
    refine ⟨fun t ht ↦ ?_, fun s hs t ht ↦ ?_⟩
    · rcases List.mem_cons.mp ht with rfl | hrest
      · exact lt_of_lt_of_le hcid.1 hrid.1
      · exact hr.1 t hrest
    · rcases List.mem_append.mp hs with hcs | hrs
      · exact lt_of_lt_of_le (hc s hcs t ht) hrid.1
      · exact hr.2 s hrs t ht

end

/-- Preservation of Check 4 (Session Fidelity) under AST-to-IR compilation for closed global
session types. -/
theorem extractIRGraph_valid {G : GlobalType} (hcl : G.Closed []) :
    checkValid (extractIRGraph G) = true := by
  rw [checkValid_eq_true_iff]
  intro s hs t ht
  have hlt := compileGlobal_targets_lt 0 [] (fun _ h ↦ by cases h) G hcl s hs t ht
  have hids := (compileGlobal_ids 0 [] G).2
  unfold extractIRGraph
  rw [IRGraph.stateIds_mk, hids, List.mem_range']
  exact ⟨t.target, by omega, by omega⟩

/-! #### Preservation of Check 2 (Guarded Recursion & Full `ε`-Acyclicity) -/

private def LtDepthOrder (d : StateId → ℕ) (v u : StateId) : Prop :=
  d v < d u ∨ (d v = d u ∧ u < v)

private theorem ltDepthOrder_irrefl (d : StateId → ℕ) (u : StateId) :
    ¬ LtDepthOrder d u u := by
  rintro (h | ⟨_, h⟩) <;> exact Nat.lt_irrefl _ h

private theorem ltDepthOrder_trans (d : StateId → ℕ) {w v u : StateId}
    (h1 : LtDepthOrder d w v) (h2 : LtDepthOrder d v u) : LtDepthOrder d w u := by
  rcases h1 with h1 | ⟨he1, hlt1⟩ <;> rcases h2 with h2 | ⟨he2, hlt2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1 ▸ h2)
  · exact Or.inr ⟨he1.trans he2, lt_trans hlt2 hlt1⟩

private theorem acyclic_of_ltDepthOrder {P : IRGraph} {d : StateId → ℕ}
    (hstep : ∀ u v, P.EpsStep u v → LtDepthOrder d v u) : Relation.Acyclic P.EpsStep := by
  refine ⟨fun u hcycle ↦ ltDepthOrder_irrefl d u ?_⟩
  have htrans : ∀ {a b : StateId}, Relation.TransGen P.EpsStep a b → LtDepthOrder d b a := by
    intro a b h
    induction h with
    | single hab => exact hstep _ _ hab
    | tail _ hbc ih => exact ltDepthOrder_trans d (hstep _ _ hbc) ih
  exact htrans hcycle

mutual

private def assignDepth (nextId : StateId) (d : ℕ) (base : StateId → ℕ) :
    GlobalType → StateId × (StateId → ℕ)
  | .end_ => (nextId + 1, fun k ↦ if k = nextId then d else base k)
  | .choice _ _ branches =>
    assignDepthBranches (nextId + 1) (d + 1) (fun k ↦ if k = nextId then d else base k) branches
  | .mu _ _ _ _ _ body =>
    assignDepth (nextId + 1) d (fun k ↦ if k = nextId then d else base k) body
  | .recur _ _ => (nextId + 1, fun k ↦ if k = nextId then d else base k)

private def assignDepthBranches (nextId : StateId) (d : ℕ) (base : StateId → ℕ) :
    List ChoiceBranch → StateId × (StateId → ℕ)
  | [] => (nextId, base)
  | .mk _ _ _ _ cont :: rest =>
    let res := assignDepth nextId d base cont
    assignDepthBranches res.1 d res.2 rest

end

mutual

private theorem assignDepth_fst (nextId : StateId) (d : ℕ) (base : StateId → ℕ)
    (recEnv : List RecEntry) :
    ∀ G : GlobalType,
      (assignDepth nextId d base G).1 = (compileGlobal nextId recEnv G).1
  | .end_ => rfl
  | .choice s r branches =>
    assignDepthBranches_fst (nextId + 1) (d + 1) (fun k ↦ if k = nextId then d else base k)
      recEnv s r branches
  | .mu X v _ φ _ body =>
    assignDepth_fst (nextId + 1) d (fun k ↦ if k = nextId then d else base k)
      (RecEntry.mk X (nextId + 1) v φ :: recEnv) body
  | .recur _ _ => rfl

private theorem assignDepthBranches_fst (nextId : StateId) (d : ℕ) (base : StateId → ℕ)
    (recEnv : List RecEntry) (s r : Participant) :
    ∀ bs : List ChoiceBranch,
      (assignDepthBranches nextId d base bs).1 = (compileBranches nextId recEnv s r bs).1
  | [] => rfl
  | .mk _ _ _ _ cont :: rest => by
    simp only [assignDepthBranches, compileBranches]
    rw [assignDepth_fst nextId d base recEnv cont]
    exact assignDepthBranches_fst (compileGlobal nextId recEnv cont).1 d
      (assignDepth nextId d base cont).2 recEnv s r rest

end

mutual

private theorem assignDepth_frame (nextId : StateId) (d : ℕ) (base : StateId → ℕ) :
    ∀ G : GlobalType, ∀ k : StateId, k < nextId →
      (assignDepth nextId d base G).2 k = base k
  | .end_, k, hk => by simp [assignDepth, Nat.ne_of_lt hk]
  | .choice _ _ branches, k, hk => by
    have h := assignDepthBranches_frame (nextId + 1) (d + 1)
      (fun m ↦ if m = nextId then d else base m) branches k (Nat.lt_succ_of_lt hk)
    simpa [assignDepth, Nat.ne_of_lt hk] using h
  | .mu _ _ _ _ _ body, k, hk => by
    have h := assignDepth_frame (nextId + 1) d
      (fun m ↦ if m = nextId then d else base m) body k (Nat.lt_succ_of_lt hk)
    simpa [assignDepth, Nat.ne_of_lt hk] using h
  | .recur _ _, k, hk => by simp [assignDepth, Nat.ne_of_lt hk]

private theorem assignDepthBranches_frame (nextId : StateId) (d : ℕ) (base : StateId → ℕ) :
    ∀ bs : List ChoiceBranch, ∀ k : StateId, k < nextId →
      (assignDepthBranches nextId d base bs).2 k = base k
  | [], _, _ => rfl
  | .mk _ _ _ _ cont :: rest, k, hk => by
    have hlt : nextId < (assignDepth nextId d base cont).1 := by
      rw [assignDepth_fst nextId d base [] cont]
      exact (compileGlobal_ids nextId [] cont).1
    have h1 := assignDepth_frame nextId d base cont k hk
    have h2 := assignDepthBranches_frame (assignDepth nextId d base cont).1 d
      (assignDepth nextId d base cont).2 rest k (lt_trans hk hlt)
    simpa [assignDepthBranches, h1] using h2

end

private theorem assignDepth_root (nextId : StateId) (d : ℕ) (base : StateId → ℕ) (G : GlobalType) :
    (assignDepth nextId d base G).2 nextId = d := by
  cases G with
  | end_ => simp [assignDepth]
  | choice _ _ branches =>
    have h := assignDepthBranches_frame (nextId + 1) (d + 1)
      (fun m ↦ if m = nextId then d else base m) branches nextId (Nat.lt_succ_self nextId)
    simpa [assignDepth] using h
  | mu _ _ _ _ _ body =>
    have h := assignDepth_frame (nextId + 1) d
      (fun m ↦ if m = nextId then d else base m) body nextId (Nat.lt_succ_self nextId)
    simpa [assignDepth] using h
  | recur _ _ => simp [assignDepth]

mutual

private theorem compileGlobal_eps_ltDepth (nextId : StateId) (d : ℕ) (base : StateId → ℕ)
    (recEnv : List RecEntry) (unguarded : List RecVar) (f : StateId → ℕ) :
    ∀ G : GlobalType,
      G.Closed (recEnv.map (·.recVar)) →
      G.Guarded unguarded →
      (∀ e ∈ recEnv, e.targetId ≤ nextId ∧ f e.targetId ≤ d ∧
        (e.recVar ∉ unguarded → f e.targetId < d)) →
      (∀ k, k < (compileGlobal nextId recEnv G).1 → f k = (assignDepth nextId d base G).2 k) →
      ∀ s ∈ (compileGlobal nextId recEnv G).2, ∀ t ∈ s.transitions, t.kind = .internal →
        LtDepthOrder f t.target s.id
  | .end_, _, _, _, _, s, hs, t, ht, _ => by
    simp only [compileGlobal, List.mem_singleton] at hs
    subst hs
    cases ht
  | .choice sender receiver branches, hcl, hgd, henv, hagree, s, hs, t, ht, hkind => by
    simp only [GlobalType.closed_choice, GlobalType.guarded_choice] at hcl hgd
    simp only [compileGlobal, List.mem_cons] at hs
    rcases hs with rfl | hrest
    · exfalso
      exact compileBranches_tr_comm (nextId + 1) recEnv sender receiver branches t ht hkind
    · have henv' : ∀ e ∈ recEnv, e.targetId ≤ nextId + 1 ∧ f e.targetId ≤ d + 1 ∧
          (e.recVar ∉ ([] : List RecVar) → f e.targetId < d + 1) := by
        intro e he
        rcases henv e he with ⟨hle, hdle, _⟩
        exact ⟨Nat.le_succ_of_le hle, Nat.le_succ_of_le hdle, fun _ ↦ Nat.lt_succ_of_le hdle⟩
      exact compileBranches_eps_ltDepth (nextId + 1) (d + 1)
        (fun m ↦ if m = nextId then d else base m) recEnv sender receiver f branches
        hcl hgd henv' hagree s hrest t ht hkind
  | .mu X v τ φ e₀ body, hcl, hgd, henv, hagree, s, hs, t, ht, hkind => by
    simp only [GlobalType.closed_mu, GlobalType.guarded_mu] at hcl hgd
    let recEnv' := RecEntry.mk X (nextId + 1) v φ :: recEnv
    have hids := compileGlobal_ids (nextId + 1) recEnv' body
    have hfd_root : f nextId = d := by
      have hlt : nextId < (compileGlobal nextId recEnv (.mu X v τ φ e₀ body)).1 := by
        simpa [compileGlobal] using Nat.lt_trans (Nat.lt_succ_self _) hids.1
      have h1 := hagree nextId hlt
      have h2 := assignDepth_root nextId d base (.mu X v τ φ e₀ body)
      exact h1.trans h2
    have hfd_body : f (nextId + 1) = d := by
      have h1 := hagree (nextId + 1) (by simpa [compileGlobal] using hids.1)
      have h2 := assignDepth_root (nextId + 1) d (fun m ↦ if m = nextId then d else base m) body
      simpa [assignDepth] using h1.trans h2
    simp only [compileGlobal, List.mem_cons] at hs
    rcases hs with rfl | hrest
    · simp only [List.mem_singleton] at ht
      subst ht
      right
      exact ⟨by rw [hfd_body, hfd_root], Nat.lt_succ_self nextId⟩
    · rcases (mem_markMuState_iff _ _ _).mp hrest with ⟨s₀, hs₀, rfl⟩
      have henv' : ∀ e ∈ recEnv', e.targetId ≤ nextId + 1 ∧ f e.targetId ≤ d ∧
          (e.recVar ∉ (X :: unguarded) → f e.targetId < d) := by
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · refine ⟨le_rfl, le_of_eq hfd_body, fun hnot ↦ ?_⟩
          exact absurd List.mem_cons_self hnot
        · rcases henv e hmem with ⟨hle, hdle, hlt⟩
          exact ⟨Nat.le_succ_of_le hle, hdle, fun hnot ↦
            hlt (fun hmemu ↦ hnot (List.mem_cons_of_mem _ hmemu))⟩
      have ht₀ : t ∈ s₀.transitions := by
        by_cases hid : s₀.id = nextId + 1
        · simpa [hid] using ht
        · have hb : (s₀.id == nextId + 1) = false := beq_eq_false_iff_ne.mpr hid
          simpa [hb] using ht
      have hres := compileGlobal_eps_ltDepth (nextId + 1) d
        (fun m ↦ if m = nextId then d else base m) recEnv' (X :: unguarded) f body
        hcl hgd henv' hagree s₀ hs₀ t ht₀ hkind
      by_cases hid : s₀.id = nextId + 1
      · simpa [hid] using hres
      · have hb : (s₀.id == nextId + 1) = false := beq_eq_false_iff_ne.mpr hid
        simpa [hb] using hres
  | .recur X e, hcl, hgd, henv, hagree, s, hs, t, ht, _ => by
    simp only [GlobalType.closed_recur, GlobalType.guarded_recur] at hcl hgd
    rcases lookupRec_isSome_of_mem hcl with ⟨entry, hentry, hlu, hvar⟩
    simp only [compileGlobal, hlu, List.mem_singleton] at hs
    subst hs
    simp only [List.mem_singleton] at ht
    subst ht
    have hfd_root : f nextId = d := by
      have h1 := hagree nextId (by simp [compileGlobal])
      have h2 := assignDepth_root nextId d base (.recur X e)
      exact h1.trans h2
    rcases henv entry hentry with ⟨_, _, hlt⟩
    left
    rw [hfd_root]
    exact hlt (hvar ▸ hgd)

private theorem compileBranches_tr_comm (nextId : StateId) (recEnv : List RecEntry)
    (sender receiver : Participant) :
    ∀ bs : List ChoiceBranch, ∀ t ∈ (compileBranches nextId recEnv sender receiver bs).2.1,
      t.kind ≠ .internal
  | [], _, ht => by cases ht
  | .mk _ _ _ _ cont :: rest, t, ht => by
    simp only [compileBranches, List.mem_cons] at ht
    rcases ht with rfl | hrest
    · intro h
      cases h
    · exact compileBranches_tr_comm (compileGlobal nextId recEnv cont).1 recEnv sender receiver
        rest t hrest

private theorem compileBranches_eps_ltDepth (nextId : StateId) (d : ℕ) (base : StateId → ℕ)
    (recEnv : List RecEntry) (sender receiver : Participant) (f : StateId → ℕ) :
    ∀ bs : List ChoiceBranch,
      GlobalType.ClosedBranches (recEnv.map (·.recVar)) bs →
      GlobalType.GuardedBranches bs →
      (∀ e ∈ recEnv, e.targetId ≤ nextId ∧ f e.targetId ≤ d ∧
        (e.recVar ∉ ([] : List RecVar) → f e.targetId < d)) →
      (∀ k, k < (compileBranches nextId recEnv sender receiver bs).1 →
        f k = (assignDepthBranches nextId d base bs).2 k) →
      ∀ s ∈ (compileBranches nextId recEnv sender receiver bs).2.2, ∀ t ∈ s.transitions,
        t.kind = .internal → LtDepthOrder f t.target s.id
  | [], _, _, _, _, _, hs, _, _, _ => by cases hs
  | .mk lbl vars ty φ cont :: rest, hcl, hgd, henv, hagree, s, hs, t, ht, hkind => by
    rw [GlobalType.closedBranches_cons_iff] at hcl
    rw [GlobalType.guardedBranches_cons_iff] at hgd
    simp only [ChoiceBranch.cont_mk] at hcl hgd
    have hcid := compileGlobal_ids nextId recEnv cont
    have hrid :=
      compileBranches_ids (compileGlobal nextId recEnv cont).1 recEnv sender receiver rest
    have hfst : (assignDepth nextId d base cont).1 = (compileGlobal nextId recEnv cont).1 :=
      assignDepth_fst nextId d base recEnv cont
    simp only [compileBranches, List.mem_append] at hs
    rcases hs with hcs | hrs
    · have hagree_c : ∀ k, k < (compileGlobal nextId recEnv cont).1 →
          f k = (assignDepth nextId d base cont).2 k := by
        intro k hk
        have h1 := hagree k (lt_of_lt_of_le hk hrid.1)
        have h2 := assignDepthBranches_frame (assignDepth nextId d base cont).1 d
          (assignDepth nextId d base cont).2 rest k (hfst ▸ hk)
        simpa [assignDepthBranches] using h1.trans h2
      exact compileGlobal_eps_ltDepth nextId d base recEnv [] f cont hcl.1 hgd.1 henv hagree_c
        s hcs t ht hkind
    · have henv_r : ∀ e ∈ recEnv, e.targetId ≤ (compileGlobal nextId recEnv cont).1 ∧
          f e.targetId ≤ d ∧ (e.recVar ∉ ([] : List RecVar) → f e.targetId < d) := by
        intro e he
        rcases henv e he with ⟨hle, hdle, hlt⟩
        exact ⟨le_trans hle (le_of_lt hcid.1), hdle, hlt⟩
      have hagree_r : ∀ k,
          k < (compileBranches (compileGlobal nextId recEnv cont).1 recEnv sender receiver rest).1 →
          f k = (assignDepthBranches (compileGlobal nextId recEnv cont).1 d
            (assignDepth nextId d base cont).2 rest).2 k := by
        intro k hk
        simpa [assignDepthBranches, hfst] using hagree k hk
      exact compileBranches_eps_ltDepth (compileGlobal nextId recEnv cont).1 d
        (assignDepth nextId d base cont).2 recEnv sender receiver f rest hcl.2 hgd.2 henv_r
        hagree_r s hrs t ht hkind

end

/-- Compilation of any closed, guarded global session type produces an `ε`-acyclic IR graph
(`Relation.Acyclic`, `Cslib.Foundations.Relation.Defs`). -/
theorem extractIRGraph_epsAcyclic {G : GlobalType} (hcl : G.Closed [])
    (hgd : checkGuardedGlobal G = true) :
    Relation.Acyclic (extractIRGraph G).EpsStep := by
  have hgd' : G.Guarded [] := (checkGuardedGlobal_eq_true_iff G).mp hgd
  let f : StateId → ℕ := (assignDepth 0 0 (fun _ ↦ 0) G).2
  refine acyclic_of_ltDepthOrder (d := f) fun u v hstep ↦ ?_
  rcases ((extractIRGraph G).epsStep_iff u v).mp hstep with ⟨s, hs, rfl, t, ht, hkind, rfl⟩
  exact compileGlobal_eps_ltDepth 0 0 (fun _ ↦ 0) [] [] f G hcl hgd'
    (fun _ h ↦ by cases h) (fun _ _ ↦ rfl) s hs t ht hkind

/-- Compilation of any closed, guarded global session type passes Check 2 (`checkGuarded`). -/
theorem extractIRGraph_guarded {G : GlobalType} (hcl : G.Closed [])
    (hgd : checkGuardedGlobal G = true) :
    checkGuarded (extractIRGraph G) = true :=
  checkGuarded_of_checkEpsAcyclic
    ((checkEpsAcyclic_eq_true_iff _).mpr (extractIRGraph_epsAcyclic hcl hgd))

/-- Master structural preservation theorem for AST-to-IR compilation (`main.tex:412, 477-478,
516`): any closed, guarded, label-unique global RMPST with non-empty choices compiles to an IR
graph passing all four Platum well-formedness checks. -/
theorem extractIRGraph_wellFormed {G : GlobalType}
    (huniq : checkUniqueGlobal G = true)
    (hgd : checkGuardedGlobal G = true)
    (hcl : G.Closed [])
    (hne : G.NonEmptyChoices) :
    checkWellFormed (extractIRGraph G) = true ∧ (extractIRGraph G).WellFormed := by
  have h1 : checkGraphUniqueLabels (extractIRGraph G) = true :=
    (extractIRGraph_uniqueLabels_iff G).mpr huniq
  have h2 : checkGuarded (extractIRGraph G) = true := extractIRGraph_guarded hcl hgd
  have h3 : checkProgress (extractIRGraph G) = true := extractIRGraph_progress hne
  have h4 : checkValid (extractIRGraph G) = true := extractIRGraph_valid hcl
  have hwf : checkWellFormed (extractIRGraph G) = true := by
    rw [checkWellFormed_eq_true_iff]
    exact ⟨(checkGraphUniqueLabels_eq_true_iff _).mp h1,
      (checkGuarded_eq_true_iff _).mp h2,
      (checkProgress_eq_true_iff _).mp h3,
      (checkValid_eq_true_iff _).mp h4⟩
  exact ⟨hwf, (checkWellFormed_eq_true_iff _).mp hwf⟩

end Papers.arxiv_2604_03886
