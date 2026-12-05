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

public import Papers.arxiv_2604_03886.Extraction
import Mathlib.Tactic.Ext

/-!
# Platum Direct Translation Semantics (`\mathcal{T}`) to C Guards

Formalizes Section 4.2 of Platum (`arXiv:2604.03886`, `main.tex:520-582`):
- Variable resolution context `VarContext` separating transient message payload variables
  `\Gamma_{local}` (`payload.v`) from persistent monitor context variables (`mon->ctx.v`);
- Structured C storage locations (`CLoc`), C arithmetic expressions (`CArithExpr`), and C
  boolean guards (`CBoolExpr`) with concrete evaluation over `(ρPayload, ρCtx)` and exact C
  pretty-printing matching `main.tex:527-534` and Figure 4 (`main.tex:551-581`);
- End-to-end scope-confusion-free semantic preservation theorems connecting Meta-F* reflected
  refinements (`FStarTerm`), reified predicates (`RefProp`), and synthesized C guards.

## Main definitions

- `VarContext`, `mergedEnv`: payload vs. persistent monitor-context variable scoping.
- `CLoc`, `CArithExpr`, `CBoolExpr`, `evalCArith`, `evalCBool`: typed C guard AST and semantics.
- `translateArith`, `translateProp`, `translateArithToCString`, `translatePropToCString`: direct
  translation semantics `\mathcal{T}(t, \Gamma)`.

## Main results

- `translatePropToCString_and`, `translatePropToCString_or`, `translatePropToCString_eq`,
  `translatePropToCString_not`, `translateArithToCString_var_local`,
  `translateArithToCString_var_ctx`: exact correspondence with the rules of `main.tex:527-534`.
- `evalCArith_translateArith`, `evalCBool_translateProp`, `evalCBool_of_reifyProp`,
  `evalCBool_of_extractBinder`: semantic preservation across the entire F*-to-C pipeline.
- `figure4_reification_and_translation`: exact reproduction of Figure 4 (`main.tex:551-573`).
-/

public section

namespace Papers.arxiv_2604_03886

/-- Variable context `\Gamma` partitioning transient local payload fields (`\Gamma_{local}`)
from persistent monitor context variables (`main.tex:524, 532-533`). -/
@[ext]
structure VarContext : Type where
  /-- Variables bound in the current message payload (`\Gamma_{local}`). -/
  localVars : List String
  deriving DecidableEq, Repr

/-- Combined valuation resolving variables in `\Gamma_{local}` to the transient message payload
`ρPayload` and all other variables to the persistent monitor context `ρCtx`. -/
def mergedEnv (Γ : VarContext) (ρPayload ρCtx : Env) : Env :=
  fun v ↦ if Γ.localVars.contains v then ρPayload v else ρCtx v

/-- Variables in `\Gamma_{local}` resolve to `ρPayload`. -/
@[simp]
theorem mergedEnv_of_mem {Γ : VarContext} {v : String} (h : v ∈ Γ.localVars)
    (ρPayload ρCtx : Env) :
    mergedEnv Γ ρPayload ρCtx v = ρPayload v := by
  simp [mergedEnv, h]

/-- Variables outside `\Gamma_{local}` resolve to `ρCtx`. -/
@[simp]
theorem mergedEnv_of_not_mem {Γ : VarContext} {v : String} (h : v ∉ Γ.localVars)
    (ρPayload ρCtx : Env) :
    mergedEnv Γ ρPayload ρCtx v = ρCtx v := by
  simp [mergedEnv, h]

/-- With an empty local variable context, `mergedEnv` reduces to the persistent context `ρCtx`. -/
@[simp]
theorem mergedEnv_nil (ρPayload ρCtx : Env) :
    mergedEnv { localVars := [] } ρPayload ρCtx = ρCtx := by
  funext v
  simp [mergedEnv]

/-- Target C memory location for a resolved variable (`main.tex:523, 532-533`). -/
inductive CLoc : Type where
  /-- Transient field in the current message payload (`payload.v`). -/
  | payload (var : String) : CLoc
  /-- Persistent state variable in the monitor context (`mon->ctx.v`). -/
  | ctx (var : String) : CLoc
  deriving DecidableEq, Repr

/-- Synthesized C arithmetic expression over resolved storage locations. -/
inductive CArithExpr : Type where
  /-- Integer literal constant. -/
  | const (val : ℤ) : CArithExpr
  /-- Resolved C storage location (`payload.v` or `mon->ctx.v`). -/
  | loc (l : CLoc) : CArithExpr
  /-- Binary C arithmetic operator. -/
  | binOp (op : ArithOp) (lhs rhs : CArithExpr) : CArithExpr
  deriving DecidableEq, Repr

/-- Synthesized C boolean guard expression over resolved storage locations. -/
inductive CBoolExpr : Type where
  /-- Boolean literal (`true` / `false`). -/
  | boolConst (val : Bool) : CBoolExpr
  /-- Relational comparison between two C arithmetic expressions. -/
  | rel (op : RelOp) (lhs rhs : CArithExpr) : CBoolExpr
  /-- C logical negation (`!`). -/
  | not (arg : CBoolExpr) : CBoolExpr
  /-- C logical conjunction (`&&`). -/
  | and (lhs rhs : CBoolExpr) : CBoolExpr
  /-- C logical disjunction (`||`). -/
  | or (lhs rhs : CBoolExpr) : CBoolExpr
  deriving DecidableEq, Repr

/-- Read a C storage location from `(ρPayload, ρCtx)`. -/
def evalCLoc (ρPayload ρCtx : Env) : CLoc → ℤ
  | .payload v => ρPayload v
  | .ctx v => ρCtx v

@[simp] theorem evalCLoc_payload (ρPayload ρCtx : Env) (v : String) :
    evalCLoc ρPayload ρCtx (.payload v) = ρPayload v := by rfl

@[simp] theorem evalCLoc_ctx (ρPayload ρCtx : Env) (v : String) :
    evalCLoc ρPayload ρCtx (.ctx v) = ρCtx v := by rfl

/-- Evaluate a C arithmetic expression against `(ρPayload, ρCtx)`. -/
def evalCArith (ρPayload ρCtx : Env) : CArithExpr → ℤ
  | .const n => n
  | .loc l => evalCLoc ρPayload ρCtx l
  | .binOp op l r => evalArithOp op (evalCArith ρPayload ρCtx l) (evalCArith ρPayload ρCtx r)

@[simp] theorem evalCArith_const (ρPayload ρCtx : Env) (n : ℤ) :
    evalCArith ρPayload ρCtx (.const n) = n := by rfl

@[simp] theorem evalCArith_loc (ρPayload ρCtx : Env) (l : CLoc) :
    evalCArith ρPayload ρCtx (.loc l) = evalCLoc ρPayload ρCtx l := by rfl

@[simp] theorem evalCArith_binOp (ρPayload ρCtx : Env) (op : ArithOp) (l r : CArithExpr) :
    evalCArith ρPayload ρCtx (.binOp op l r) =
      evalArithOp op (evalCArith ρPayload ρCtx l) (evalCArith ρPayload ρCtx r) := by rfl

/-- Evaluate a C boolean guard expression against `(ρPayload, ρCtx)`. -/
def evalCBool (ρPayload ρCtx : Env) : CBoolExpr → Bool
  | .boolConst b => b
  | .rel op l r => evalRelOp op (evalCArith ρPayload ρCtx l) (evalCArith ρPayload ρCtx r)
  | .not e => !evalCBool ρPayload ρCtx e
  | .and l r => evalCBool ρPayload ρCtx l && evalCBool ρPayload ρCtx r
  | .or l r => evalCBool ρPayload ρCtx l || evalCBool ρPayload ρCtx r

@[simp] theorem evalCBool_boolConst (ρPayload ρCtx : Env) (b : Bool) :
    evalCBool ρPayload ρCtx (.boolConst b) = b := by rfl

@[simp] theorem evalCBool_rel (ρPayload ρCtx : Env) (op : RelOp) (l r : CArithExpr) :
    evalCBool ρPayload ρCtx (.rel op l r) =
      evalRelOp op (evalCArith ρPayload ρCtx l) (evalCArith ρPayload ρCtx r) := by rfl

@[simp] theorem evalCBool_not (ρPayload ρCtx : Env) (e : CBoolExpr) :
    evalCBool ρPayload ρCtx (.not e) = !evalCBool ρPayload ρCtx e := by rfl

@[simp] theorem evalCBool_and (ρPayload ρCtx : Env) (l r : CBoolExpr) :
    evalCBool ρPayload ρCtx (.and l r) =
      (evalCBool ρPayload ρCtx l && evalCBool ρPayload ρCtx r) := by rfl

@[simp] theorem evalCBool_or (ρPayload ρCtx : Env) (l r : CBoolExpr) :
    evalCBool ρPayload ρCtx (.or l r) =
      (evalCBool ρPayload ρCtx l || evalCBool ρPayload ρCtx r) := by rfl

/-- Context-sensitive variable resolution (`main.tex:532-533`): resolves `v ∈ \Gamma_{local}`
to `payload.v` and all other variables to `mon->ctx.v`. -/
def resolveVar (Γ : VarContext) (v : String) : CLoc :=
  if Γ.localVars.contains v then .payload v else .ctx v

/-- Direct AST translation `\mathcal{T}` on arithmetic expressions. -/
def translateArith (Γ : VarContext) : ArithExpr → CArithExpr
  | .const n => .const n
  | .var v => .loc (resolveVar Γ v)
  | .binOp op l r => .binOp op (translateArith Γ l) (translateArith Γ r)

@[simp] theorem translateArith_const (Γ : VarContext) (n : ℤ) :
    translateArith Γ (.const n) = .const n := by rfl

@[simp] theorem translateArith_var (Γ : VarContext) (v : String) :
    translateArith Γ (.var v) = .loc (resolveVar Γ v) := by rfl

@[simp] theorem translateArith_binOp (Γ : VarContext) (op : ArithOp) (l r : ArithExpr) :
    translateArith Γ (.binOp op l r) =
      .binOp op (translateArith Γ l) (translateArith Γ r) := by rfl

/-- Direct AST translation `\mathcal{T}` on refinement predicates. -/
def translateProp (Γ : VarContext) : RefProp → CBoolExpr
  | .boolConst b => .boolConst b
  | .rel op l r => .rel op (translateArith Γ l) (translateArith Γ r)
  | .not e => .not (translateProp Γ e)
  | .and l r => .and (translateProp Γ l) (translateProp Γ r)
  | .or l r => .or (translateProp Γ l) (translateProp Γ r)

@[simp] theorem translateProp_boolConst (Γ : VarContext) (b : Bool) :
    translateProp Γ (.boolConst b) = .boolConst b := by rfl

@[simp] theorem translateProp_rel (Γ : VarContext) (op : RelOp) (l r : ArithExpr) :
    translateProp Γ (.rel op l r) = .rel op (translateArith Γ l) (translateArith Γ r) := by rfl

@[simp] theorem translateProp_not (Γ : VarContext) (e : RefProp) :
    translateProp Γ (.not e) = .not (translateProp Γ e) := by rfl

@[simp] theorem translateProp_and (Γ : VarContext) (l r : RefProp) :
    translateProp Γ (.and l r) = .and (translateProp Γ l) (translateProp Γ r) := by rfl

@[simp] theorem translateProp_or (Γ : VarContext) (l r : RefProp) :
    translateProp Γ (.or l r) = .or (translateProp Γ l) (translateProp Γ r) := by rfl

/-- Print a C storage location (`payload.v` or `mon->ctx.v`, `main.tex:532-533`). -/
def CLoc.toCString : CLoc → String
  | .payload v => "payload." ++ v
  | .ctx v => "mon->ctx." ++ v

@[simp] theorem CLoc.toCString_payload (v : String) :
    (CLoc.payload v).toCString = "payload." ++ v := by rfl

@[simp] theorem CLoc.toCString_ctx (v : String) :
    (CLoc.ctx v).toCString = "mon->ctx." ++ v := by rfl

/-- Print a binary arithmetic operator in C syntax. -/
def ArithOp.toCString : ArithOp → String
  | .add => " + "
  | .sub => " - "
  | .mul => " * "
  | .div => " / "

/-- Print a relational operator in C syntax. -/
def RelOp.toCString : RelOp → String
  | .eq => " == "
  | .ne => " != "
  | .lt => " < "
  | .le => " <= "
  | .gt => " > "
  | .ge => " >= "

private def digitChar (d : ℕ) : Char :=
  match d with
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | _ => '9'

private def natToChars (n : ℕ) : List Char :=
  if h : n < 10 then [digitChar n]
  else
    have : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
    natToChars (n / 10) ++ [digitChar (n % 10)]

/-- Format an integer literal as a C decimal string. -/
def intToCString : ℤ → String
  | .ofNat k => String.ofList (natToChars k)
  | .negSucc k => "-" ++ String.ofList (natToChars (k + 1))

/-- Recursive decimal formatting equation for natural numbers `k ≥ 10`. -/
theorem intToCString_ofNat_ge_ten (k : ℕ) (h : 10 ≤ k) :
    intToCString (k : ℤ) = intToCString ((k / 10 : ℕ) : ℤ) ++ intToCString ((k % 10 : ℕ) : ℤ) := by
  have hnotlt : ¬ k < 10 := by omega
  have hmod : k % 10 < 10 := Nat.mod_lt k (by decide)
  change String.ofList (natToChars k) =
    String.ofList (natToChars (k / 10)) ++ String.ofList (natToChars (k % 10))
  rw [natToChars.eq_def, dite_eq_right hnotlt]
  conv_rhs => rw [natToChars.eq_def (k % 10), dite_eq_left hmod]
  simp [String.ofList_append]

/-- Base decimal formatting equations for digits `0` through `9`. -/
theorem intToCString_digits :
    intToCString 0 = "0" ∧ intToCString 1 = "1" ∧ intToCString 2 = "2" ∧
    intToCString 3 = "3" ∧ intToCString 4 = "4" ∧ intToCString 5 = "5" ∧
    intToCString 6 = "6" ∧ intToCString 7 = "7" ∧ intToCString 8 = "8" ∧
    intToCString 9 = "9" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [intToCString, natToChars, digitChar]

/-- Print a synthesized C arithmetic expression (`main.tex:532-533`). -/
def CArithExpr.toCString : CArithExpr → String
  | .const n => intToCString n
  | .loc l => l.toCString
  | .binOp op l r => "(" ++ l.toCString ++ op.toCString ++ r.toCString ++ ")"

@[simp] theorem CArithExpr.toCString_const (n : ℤ) :
    (CArithExpr.const n).toCString = intToCString n := by rfl

@[simp] theorem CArithExpr.toCString_loc (l : CLoc) :
    (CArithExpr.loc l).toCString = l.toCString := by rfl

@[simp] theorem CArithExpr.toCString_binOp (op : ArithOp) (l r : CArithExpr) :
    (CArithExpr.binOp op l r).toCString =
      "(" ++ l.toCString ++ op.toCString ++ r.toCString ++ ")" := by rfl

/-- Print a synthesized C boolean guard (`main.tex:527-534`, Figure 4 `main.tex:572`). -/
def CBoolExpr.toCString : CBoolExpr → String
  | .boolConst true => "true"
  | .boolConst false => "false"
  | .rel .eq l r => l.toCString ++ " == " ++ r.toCString
  | .rel op l r => "(" ++ l.toCString ++ op.toCString ++ r.toCString ++ ")"
  | .not e => "!" ++ e.toCString
  | .and l r => "(" ++ l.toCString ++ " && " ++ r.toCString ++ ")"
  | .or l r => "(" ++ l.toCString ++ " || " ++ r.toCString ++ ")"

@[simp] theorem CBoolExpr.toCString_true :
    (CBoolExpr.boolConst true).toCString = "true" := by rfl

@[simp] theorem CBoolExpr.toCString_false :
    (CBoolExpr.boolConst false).toCString = "false" := by rfl

@[simp] theorem CBoolExpr.toCString_eq (l r : CArithExpr) :
    (CBoolExpr.rel .eq l r).toCString = l.toCString ++ " == " ++ r.toCString := by rfl

@[simp] theorem CBoolExpr.toCString_lt (l r : CArithExpr) :
    (CBoolExpr.rel .lt l r).toCString = "(" ++ l.toCString ++ " < " ++ r.toCString ++ ")" := by rfl

@[simp] theorem CBoolExpr.toCString_le (l r : CArithExpr) :
    (CBoolExpr.rel .le l r).toCString =
      "(" ++ l.toCString ++ " <= " ++ r.toCString ++ ")" := by rfl

@[simp] theorem CBoolExpr.toCString_gt (l r : CArithExpr) :
    (CBoolExpr.rel .gt l r).toCString = "(" ++ l.toCString ++ " > " ++ r.toCString ++ ")" := by rfl

@[simp] theorem CBoolExpr.toCString_ge (l r : CArithExpr) :
    (CBoolExpr.rel .ge l r).toCString =
      "(" ++ l.toCString ++ " >= " ++ r.toCString ++ ")" := by rfl

@[simp] theorem CBoolExpr.toCString_ne (l r : CArithExpr) :
    (CBoolExpr.rel .ne l r).toCString =
      "(" ++ l.toCString ++ " != " ++ r.toCString ++ ")" := by rfl

@[simp] theorem CBoolExpr.toCString_not (e : CBoolExpr) :
    (CBoolExpr.not e).toCString = "!" ++ e.toCString := by rfl

@[simp] theorem CBoolExpr.toCString_and (l r : CBoolExpr) :
    (CBoolExpr.and l r).toCString = "(" ++ l.toCString ++ " && " ++ r.toCString ++ ")" := by rfl

@[simp] theorem CBoolExpr.toCString_or (l r : CBoolExpr) :
    (CBoolExpr.or l r).toCString = "(" ++ l.toCString ++ " || " ++ r.toCString ++ ")" := by rfl

/-- String-level direct translation `\mathcal{T}(e, \Gamma)` for arithmetic expressions
(`main.tex:532-533`). -/
def translateArithToCString (Γ : VarContext) (e : ArithExpr) : String :=
  (translateArith Γ e).toCString

/-- String-level direct translation `\mathcal{T}(\phi, \Gamma)` for refinement predicates
(`main.tex:527-534`). -/
def translatePropToCString (Γ : VarContext) (φ : RefProp) : String :=
  (translateProp Γ φ).toCString

/-- Translation rule for logical conjunction (`main.tex:528`). -/
theorem translatePropToCString_and (Γ : VarContext) (l r : RefProp) :
    translatePropToCString Γ (.and l r) =
      "(" ++ translatePropToCString Γ l ++ " && " ++ translatePropToCString Γ r ++ ")" := by
  simp [translatePropToCString]

/-- Translation rule for logical disjunction (`main.tex:529`). -/
theorem translatePropToCString_or (Γ : VarContext) (l r : RefProp) :
    translatePropToCString Γ (.or l r) =
      "(" ++ translatePropToCString Γ l ++ " || " ++ translatePropToCString Γ r ++ ")" := by
  simp [translatePropToCString]

/-- Translation rule for equality (`main.tex:530`). -/
theorem translatePropToCString_eq (Γ : VarContext) (l r : ArithExpr) :
    translatePropToCString Γ (.rel .eq l r) =
      translateArithToCString Γ l ++ " == " ++ translateArithToCString Γ r := by
  simp [translatePropToCString, translateArithToCString]

/-- Translation rule for logical negation (`main.tex:531`). -/
theorem translatePropToCString_not (Γ : VarContext) (e : RefProp) :
    translatePropToCString Γ (.not e) = "!" ++ translatePropToCString Γ e := by
  simp [translatePropToCString]

/-- Translation rule for strict less-than (`<`). -/
theorem translatePropToCString_lt (Γ : VarContext) (l r : ArithExpr) :
    translatePropToCString Γ (.rel .lt l r) =
      "(" ++ translateArithToCString Γ l ++ " < " ++ translateArithToCString Γ r ++ ")" := by
  simp [translatePropToCString, translateArithToCString]

/-- Translation rule for greater-than-or-equal (`>=`). -/
theorem translatePropToCString_ge (Γ : VarContext) (l r : ArithExpr) :
    translatePropToCString Γ (.rel .ge l r) =
      "(" ++ translateArithToCString Γ l ++ " >= " ++ translateArithToCString Γ r ++ ")" := by
  simp [translatePropToCString, translateArithToCString]

/-- Translation rule for an integer literal constant. -/
theorem translateArithToCString_const (Γ : VarContext) (n : ℤ) :
    translateArithToCString Γ (.const n) = intToCString n := by
  simp [translateArithToCString]

/-- Translation rule for a local payload variable `v ∈ \Gamma_{local}` (`main.tex:532`). -/
theorem translateArithToCString_var_local {Γ : VarContext} {v : String} (h : v ∈ Γ.localVars) :
    translateArithToCString Γ (.var v) = "payload." ++ v := by
  simp [translateArithToCString, resolveVar, h]

/-- Translation rule for a persistent monitor-context variable `v ∉ \Gamma_{local}`
(`main.tex:533`). -/
theorem translateArithToCString_var_ctx {Γ : VarContext} {v : String} (h : v ∉ Γ.localVars) :
    translateArithToCString Γ (.var v) = "mon->ctx." ++ v := by
  simp [translateArithToCString, resolveVar, h]

/-! ### Semantic Preservation Across `\mathcal{T}` and End-to-End F*-to-C Translation -/

/-- Scope-confusion-free semantic preservation for arithmetic translation (`main.tex:537`):
evaluating `translateArith Γ e` against `(ρPayload, ρCtx)` equals evaluating `e` in
`mergedEnv Γ ρPayload ρCtx`. -/
theorem evalCArith_translateArith (Γ : VarContext) (e : ArithExpr) (ρPayload ρCtx : Env) :
    evalCArith ρPayload ρCtx (translateArith Γ e) =
      evalArith (mergedEnv Γ ρPayload ρCtx) e := by
  induction e with
  | const n => simp
  | var v =>
    by_cases h : v ∈ Γ.localVars
    · simp [resolveVar, h]
    · simp [resolveVar, h]
  | binOp op l r ihl ihr =>
    simp [ihl, ihr]

/-- Scope-confusion-free semantic preservation for refinement guard translation (`main.tex:537`):
evaluating `translateProp Γ φ` against `(ρPayload, ρCtx)` equals evaluating `φ` in
`mergedEnv Γ ρPayload ρCtx`. -/
theorem evalCBool_translateProp (Γ : VarContext) (φ : RefProp) (ρPayload ρCtx : Env) :
    evalCBool ρPayload ρCtx (translateProp Γ φ) =
      evalRefProp (mergedEnv Γ ρPayload ρCtx) φ := by
  induction φ with
  | boolConst b => simp
  | rel op l r => simp [evalCArith_translateArith]
  | not e ih => simp [ih]
  | and l r ihl ihr => simp [ihl, ihr]
  | or l r ihl ihr => simp [ihl, ihr]

/-- End-to-end semantic preservation from Meta-F* refinement term through reification `\mathcal{R}`
and direct translation `\mathcal{T}` (`main.tex:512-537`). -/
theorem evalCBool_of_reifyProp {t : FStarTerm} {φ : RefProp} (hr : reifyProp t = some φ)
    (Γ : VarContext) (ρPayload ρCtx : Env) :
    evalFStarBool (mergedEnv Γ ρPayload ρCtx) t =
      some (evalCBool ρPayload ρCtx (translateProp Γ φ)) := by
  rw [evalCBool_translateProp]
  exact reifyProp_sound hr (mergedEnv Γ ρPayload ρCtx)

/-- End-to-end semantic preservation from Meta-F* binder extraction `\mathcal{E}(b)` through
direct translation `\mathcal{T}` (`main.tex:505-537`). -/
theorem evalCBool_of_extractBinder {name x : String} {τ : BaseType} {φ : FStarTerm}
    {eb : ExtractedBinder}
    (he : extractBinder { name := name, sort := .tvRefine x τ φ } = some eb)
    (Γ : VarContext) (ρPayload ρCtx : Env) :
    evalFStarBool (mergedEnv Γ ρPayload ρCtx) φ =
      some (evalCBool ρPayload ρCtx (translateProp Γ eb.guard)) := by
  have hsound := extractBinder_sound he (mergedEnv Γ ρPayload ρCtx)
  dsimp only at hsound
  rw [evalCBool_translateProp]
  exact hsound.2.2

/-- Figure 4 (`main.tex:551-573`): reifying and translating `{ x > 5 && x < 10 }` with
`\Gamma_{local} = ["x"]` produces the exact C guard `"((payload.x > 5) && (payload.x < 10))"`
and evaluates to `true` iff `5 < ρPayload "x" ∧ ρPayload "x" < 10`. -/
theorem figure4_reification_and_translation :
    let ast : FStarTerm :=
      .opLogicalAnd
        (.opGreaterThan (.tvVar "x") (.tvConstInt 5))
        (.opLessThan (.tvVar "x") (.tvConstInt 10))
    let Γ : VarContext := { localVars := ["x"] }
    ∃ φ : RefProp,
      reifyProp ast = some φ ∧
      translatePropToCString Γ φ = "((payload.x > 5) && (payload.x < 10))" ∧
      ∀ ρPayload ρCtx : Env,
        evalCBool ρPayload ρCtx (translateProp Γ φ) = true ↔
          5 < ρPayload "x" ∧ ρPayload "x" < 10 := by
  refine ⟨.and (.rel .gt (.var "x") (.const 5)) (.rel .lt (.var "x") (.const 10)),
    ?_, ?_, ?_⟩
  · simp
  · rw [translatePropToCString_and]
    simp only [translatePropToCString, translateProp_rel, translateArith_var,
      translateArith_const, CBoolExpr.toCString_gt, CBoolExpr.toCString_lt,
      CArithExpr.toCString_loc, CArithExpr.toCString_const, resolveVar,
      List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte, CLoc.toCString_payload]
    have h5 : intToCString 5 = "5" := by
      simp [intToCString, natToChars, digitChar]
    have h10 : intToCString 10 = "10" := by
      simp [intToCString, natToChars, digitChar]
    rw [h5, h10]
    rfl
  · intro ρPayload ρCtx
    rw [evalCBool_translateProp]
    simp

end Papers.arxiv_2604_03886
